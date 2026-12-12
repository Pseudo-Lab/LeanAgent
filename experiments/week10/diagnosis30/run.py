"""Run, blind, verify, and aggregate the frozen 30-case diagnosis experiment."""

import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
import fcntl
import hashlib
from itertools import product
import json
from math import comb
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile
import time
import uuid


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2] / "metrics/week10/diagnosis30"
MODELS = ("gpt-6-luna", "gpt-6-sol", "gpt-6-astra")
ARMS = ("lean", "english")
CELLS = tuple(product(MODELS, ARMS))
N = 30
EFFORT = "medium"
INSTRUCTION = (
    "The supplied attempted proof contains one substantive error. Identify the numbered step, "
    "explain why it is unwarranted, and give a justified local correction under the stated "
    "assumptions. Answer in English. No Lean proof is required. Return only a JSON object "
    "with step (integer), reason (string), and correction (string)."
)
FIELDS = {"step": int, "reason": str, "correction": str}
SCHEMA = {
    "type": "object",
    "properties": {"step": {"type": "integer"}, "reason": {"type": "string"},
                   "correction": {"type": "string"}},
    "required": list(FIELDS),
    "additionalProperties": False,
}
DISABLED = (
    "shell_tool unified_exec apps plugins multi_agent multi_agent_v2 hooks image_generation "
    "view_image sleep_tool skill_mcp_dependency_install tool_suggest memories browser_use "
    "browser_use_external computer_use in_app_browser in_app_local_automation skill_search "
    "search_tool tool_search apply_patch_freeform request_permissions_tool goals collaboration_modes "
    "artifact send_async_message agent_message_board"
).split()
RUBRIC = {"step", "reason", "correction", "alternatives"}
GRADE = {"blind_id", "location", "diagnosis", "repair", "justification"}
OUTCOMES = ("strict", "location", "diagnosis", "repair")
RESPONSE_STATUSES = {"submitted", "invalid_response", "empty_response"}
LIMIT_ERRORS = {
    "quota": r"quota|usage limit|weekly limit|rate limit|too many requests|\b429\b",
    "auth": r"unauthorized|authentication|login required|\b401\b",
    "permissions": r"forbidden|access denied|\b403\b",
    "model": r"(?:model.*(?:unsupported|not found|unavailable|not supported))|unsupported model",
    "timeout": r"timeout|timed out",
    "transport": r"connection|network|transport|disconnect|\b50[0234]\b",
}


def now():
    return datetime.now(timezone.utc).isoformat()


def atomic(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".pending-", delete=False) as temp:
        temp.write(data)
        temp.flush()
        os.fsync(temp.fileno())
    os.replace(temp.name, path)


def save(path, value):
    atomic(path, (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode())


def load(path):
    return json.loads(path.read_bytes())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def case_source(case):
    source = (case["source"] + " " + case["id"]).lower()
    if "minif2f" in source or case["id"].startswith("mini/"):
        return "miniF2F"
    if "arena" in source or case["id"].startswith("final/"):
        return "Arena Final"
    raise ValueError(f"Unknown corpus for {case['key']}")


def cases():
    records = {}
    for path in sorted((HERE / "cases").glob("*.json")):
        raw = path.read_bytes()
        case = json.loads(raw)
        for name in ("key", "id", "source", "common", *ARMS):
            if not isinstance(case.get(name), str) or not case[name].strip():
                raise ValueError(f"{path.name}: invalid {name}")
        if case["key"] != path.stem or not re.fullmatch(r"[a-zA-Z0-9_-]+", path.stem):
            raise ValueError(f"{path.name}: key mismatch")
        if set(case.get("rubric", {})) != RUBRIC:
            raise ValueError(f"{path.name}: invalid rubric fields")
        if case["lean"] == case["english"]:
            raise ValueError(f"{path.name}: identical drafts")
        case_source(case)
        records[path.stem] = case, digest(raw)
    ids = [case["id"] for case, _ in records.values()]
    if len(ids) != len(set(ids)) or len(ids) > N:
        raise ValueError("Duplicate IDs or more cases than the frozen experiment")
    return records


def prompt(case, arm):
    return (INSTRUCTION + "\n\n" + case["common"] + "\n\n" + case[arm]).encode("utf-8")


def command(model):
    cmd = ["codex", "-a", "never", "exec", "--ephemeral", "--ignore-user-config", "--ignore-rules",
           "--skip-git-repo-check", "-s", "read-only", "-m", model, "-c", 'model_reasoning_effort="medium"',
           "-c", 'web_search="disabled"', "-c", "project_doc_max_bytes=0", "--enable", "skip_host_skill_discovery"]
    for feature in DISABLED:
        cmd.extend(["--disable", feature])
    return cmd + ["--json", "--output-schema", "schema.json", "-"]


def verify_cli_configuration():
    cmd = command(MODELS[0])
    options = [item for i, flag in enumerate(cmd) if flag in ("--disable", "--enable", "-c")
               for item in cmd[i:i + 2]]
    with tempfile.TemporaryDirectory(prefix="diagnosis30-preflight-") as work:
        subprocess.run(["codex", "app-server", "--print-startup-config", *options], cwd=work,
                       stdout=subprocess.DEVNULL, check=True, timeout=20)


def folder(root, key, model, arm):
    return root / "private" / "trials" / key / model / arm


def typed_answer(value):
    return isinstance(value, dict) and set(value) == set(FIELDS) and all(
        type(value[key]) is kind for key, kind in FIELDS.items()
    )


def normalized_answer(raw):
    try:
        value = json.loads(raw)
    except (ValueError, TypeError):
        value = {}
    if not isinstance(value, dict):
        value = {}
    # Preserve any well-typed answer fields exactly, even if another field is missing.
    return {key: value[key] if type(value.get(key)) is kind else kind() for key, kind in FIELDS.items()}


def error_codes(value):
    return sorted(label for label, pattern in LIMIT_ERRORS.items() if re.search(pattern, value, re.I))


def read_events(stdout):
    events, messages, usage, thread_ids, active_models = [], [], [], [], []
    tools = set()
    tool_counts = Counter()
    for line in stdout.split(b"\n"):
        if not line.strip():
            continue
        try:
            event = json.loads(line)
            kind = event["type"]
        except (ValueError, KeyError, TypeError):
            events.append({"event": "unparsed"})
            continue
        if not isinstance(kind, str) or not re.fullmatch(r"[a-z_.]+", kind):
            kind = "unknown"
        safe = {"event": kind}
        if kind == "thread.started" and isinstance(event.get("thread_id"), str):
            thread_ids.append(digest(event["thread_id"].encode()))
            safe["thread_id_sha256"] = thread_ids[-1]
        if kind in {"thread.started", "turn.started", "turn.completed"}:
            model = event.get("model")
            if isinstance(model, str) and re.fullmatch(r"[a-zA-Z0-9_.-]{1,100}", model):
                active_models.append(model)
                safe["active_model"] = model
        if kind == "turn.completed" and isinstance(event.get("usage"), dict):
            safe["usage"] = {k: v for k, v in event["usage"].items()
                             if re.fullmatch(r"[a-z_]+_tokens", k) and type(v) is int and v >= 0}
            usage.append(safe["usage"])
        if kind in {"error", "turn.failed"}:
            safe["error_codes"] = error_codes(str(event.get("message") or event.get("error", "")))
        if kind in {"item.started", "item.updated", "item.completed"}:
            item = event.get("item", {})
            category = item.get("type", "unknown")
            if not isinstance(category, str) or not re.fullmatch(r"[a-z_]+", category):
                category = "unknown"
            safe["item_type"] = category
            if category == "agent_message" and kind == "item.completed" and isinstance(item.get("text"), str):
                messages.append(item["text"])
                safe["answer_sha256"] = digest(messages[-1].encode())
            elif category == "error":
                safe["error_codes"] = error_codes(str(item.get("message", "")))
            elif category not in {"agent_message", "reasoning"}:
                identity = (category, str(item.get("id", len(events))))
                if identity not in tools:
                    tool_counts[category] += 1
                    tools.add(identity)
        events.append(safe)
    return {
        "events": events, "public_output": messages[-1] if messages else None,
        "usage": usage[-1] if usage else None, "thread_id_sha256": thread_ids,
        "active_model": active_models[-1] if active_models else None,
        "tool_counts": dict(tool_counts), "tool_count": sum(tool_counts.values()),
    }


def trial(root, case, case_hash, model, arm):
    out = folder(root, case["key"], model, arm)
    request = prompt(case, arm)
    cmd = command(model)
    result = {
        "id": case["id"], "key": case["key"], "source": case["source"], "arm": arm,
        "requested_model": model, "requested_effort": EFFORT, "active_model": None,
        "case_sha256": case_hash, "prompt_sha256": digest(request), "command": cmd,
        "started": now(), "launch_id": uuid.uuid4().hex, "status": "launch_pending",
    }
    atomic(out / "prompt.txt", request)
    started = time.monotonic()
    stdout, stderr = b"", b""
    try:
        with tempfile.TemporaryDirectory(prefix="diagnosis30-trial-") as work:
            save(Path(work) / "schema.json", SCHEMA)
            # Persist intent before Popen. After an interruption, never repeat an ambiguous launch.
            save(out / "result.json", result)
            with subprocess.Popen(cmd, cwd=work, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, start_new_session=True) as process:
                save(out / "invocation.json", {"pid": process.pid, "launch_id": result["launch_id"]})
                try:
                    stdout, stderr = process.communicate(request, timeout=1200)
                except subprocess.TimeoutExpired:
                    process.kill()
                    stdout, stderr = process.communicate()
                    result["exception"] = "TimeoutExpired"
                result["exit_code"] = process.returncode
    except OSError as exc:
        result["exception"] = type(exc).__name__
    result.update(read_events(stdout))
    result.update(ended=now(), model_seconds=round(time.monotonic() - started, 3))
    result["service_errors"] = sorted({code for event in result["events"] for code in event.get("error_codes", [])}
                                      | set(error_codes(stderr.decode(errors="replace"))))
    tags = Counter(event["event"] for event in result["events"])
    raw = result["public_output"]
    result["answer_sha256"] = digest(raw.encode()) if raw is not None else None
    result["answer"] = normalized_answer(raw)
    if result["tool_count"]:
        result["status"] = "tool_violation"
    elif result.get("exit_code") != 0 or tags["turn.failed"] or tags["turn.completed"] != 1:
        result["status"] = "infrastructure_error"
    elif not raw or not raw.strip():
        result["status"] = "empty_response"
    else:
        try:
            value = json.loads(raw)
        except ValueError:
            value = None
        result["status"] = "submitted" if typed_answer(value) else "invalid_response"
    save(out / "result.json", result)
    print(case["key"], model, arm, result["status"], flush=True)
    return result


def rate_limits():
    messages = [
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"clientInfo": {
            "name": "diagnosis30", "title": "Diagnosis 30", "version": "1.0"}}},
        {"jsonrpc": "2.0", "method": "initialized"},
        {"jsonrpc": "2.0", "id": 2, "method": "account/rateLimits/read"},
    ]
    request = "".join(json.dumps(message) + "\n" for message in messages)
    # The server exits at EOF, which can race the asynchronous rate-limit read.
    query = (
        "import json, subprocess, sys\n"
        "p = subprocess.Popen(['codex', 'app-server', '--stdio'], stdin=subprocess.PIPE, "
        "stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)\n"
        "try:\n"
        "    p.stdin.write(sys.stdin.read()); p.stdin.flush()\n"
        "    for line in p.stdout:\n"
        "        e = json.loads(line)\n"
        "        if e.get('id') == 2:\n"
        "            print(json.dumps(e.get('result', {}))); break\n"
        "finally:\n"
        "    p.terminate(); p.wait()\n"
    )
    import sys
    try:
        response = subprocess.run([sys.executable, "-c", query], input=request, capture_output=True,
                                  text=True, timeout=15, check=True, start_new_session=True)
        data = json.loads(response.stdout)
        limits = data.get("rateLimitsByLimitId") or {"codex": data.get("rateLimits", {})}
        windows = [{key: window.get(key) for key in ("usedPercent", "windowDurationMins", "resetsAt")}
                   for item in limits.values() for name in ("primary", "secondary") if (window := item.get(name))]
        return {"checked": now(), "ordinary_usage_allowed": data.get("ordinaryUsageAllowed"), "windows": windows}
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        return {"checked": now(), "error": type(exc).__name__}


def privacy(root):
    private = root / "private"
    private.mkdir(mode=0o700, parents=True, exist_ok=True)
    if private.stat().st_mode & 0o077:
        private.chmod(0o700)
    (root / "blind").mkdir(exist_ok=True)
    (root / "grades").mkdir(exist_ok=True)


def state_for(root, records):
    state_path = root / "private" / "schedule.json"
    state = load(state_path) if state_path.exists() else {
        "admissions": {}, "permutation": random.sample(list(range(len(CELLS))), k=len(CELLS)),
    }
    admitted = state["admissions"]
    if set(admitted) - set(records):
        raise ValueError("A frozen case disappeared")
    changed = False
    for key, (case, case_hash) in records.items():
        if key in admitted:
            if admitted[key]["sha256"] != case_hash:
                raise ValueError(f"Published case changed after admission: {key}")
        else:
            admitted[key] = {"sha256": case_hash, "index": len(admitted), "id": case["id"]}
            changed = True
    if changed or not state_path.exists():
        save(state_path, state)
    return state


def schedule(state):
    admissions = sorted(state["admissions"], key=lambda key: state["admissions"][key]["index"])
    permutation = state["permutation"]
    for turn in range(len(CELLS)):
        for index, key in enumerate(admissions):
            yield key, *CELLS[permutation[(index + turn) % len(CELLS)]]


def results_on_disk(root):
    rows = {}
    for path in (root / "private" / "trials").glob("*/*/*/result.json"):
        row = load(path)
        identity = tuple(path.relative_to(root / "private" / "trials").parts[:3])
        if identity != (row["key"], row["requested_model"], row["arm"]):
            raise ValueError("Trial identity differs from its path")
        rows[identity] = row
    return rows


def publish(root, records, rows, finished):
    mapping_file = root / "private" / "blind-map.json"
    mapping = load(mapping_file) if mapping_file.exists() else []
    mapped = {tuple(item["cell"]) for item in mapping}
    eligible = {identity for identity, row in rows.items() if row["status"] in RESPONSE_STATUSES}
    if len(mapped) != len(mapping) or not mapped <= eligible:
        raise ValueError("Invalid private blind mapping")
    if len({record["blind_id"] for record in mapping}) != len(mapping):
        raise ValueError("Duplicate blind IDs")
    pending = {cell: sorted(key for key, model, arm in eligible - mapped if (model, arm) == cell)
               for cell in CELLS}
    rng = random.SystemRandom()
    published = {path.stem for path in (root / "blind").glob("*.json")}
    if published - {record["blind_id"] for record in mapping}:
        raise ValueError("Blind packet has no private assignment")

    def write_packet(record):
        opaque = record["blind_id"]
        if opaque in published:
            return
        identity = tuple(record["cell"])
        case = records[identity[0]][0]
        row = rows[identity]
        packet = {
            "blind_id": opaque, "id": case["id"], "answer": row["answer"],
            "rubric": {key: case["rubric"][key] for key in ("step", "reason", "correction", "alternatives")},
            "common": case["common"],
            "equivalence": case.get("equivalence", "The paired attempted proofs were prepared to contain the same substantive error."),
        }
        save(root / "blind" / f"{opaque}.json", packet)
        published.add(opaque)

    for item in mapping:
        write_packet(item)
    # Each complete publication batch contributes once per model and arm. Randomize
    # both the theorem drawn from each cell's ready queue and the order in the batch.
    while all(pending.values()) or (finished and any(pending.values())):
        batch = []
        for (model, arm), keys in pending.items():
            if keys:
                identity = keys.pop(rng.randrange(len(keys))), model, arm
                batch.append({"blind_id": uuid.uuid4().hex, "cell": list(identity)})
        rng.shuffle(batch)
        mapping.extend(batch)
        save(mapping_file, mapping)
        for item in batch:
            write_packet(item)
    return mapping


def execute(root, workers):
    privacy(root)
    with (root / "private" / ".run.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        verify_cli_configuration()
        metadata = root / "private" / "runner.json"
        frozen = {"codex_version": subprocess.check_output(["codex", "--version"], text=True).strip(),
                  "commands": {model: command(model) for model in MODELS}, "schema": SCHEMA,
                  "instruction": INSTRUCTION, "effort": EFFORT, "total": N * len(CELLS)}
        rows = results_on_disk(root)
        if rows and metadata.exists() and load(metadata) != frozen:
            raise ValueError("The frozen runner settings changed")
        save(metadata, frozen)
        for identity, row in rows.items():
            if row["status"] == "launch_pending":
                row.update(status="infrastructure_loss", ended=now(), exception="InterruptedLaunch")
                save(folder(root, *identity) / "result.json", row)
        inflight = {}
        stop = None
        consecutive_errors = 0
        checks_file = root / "private" / "limits.json"
        checks = load(checks_file) if checks_file.exists() else []
        next_check = 0
        with ThreadPoolExecutor(max_workers=workers) as pool:
            while True:
                records = cases()
                state = state_for(root, records)
                plan = list(schedule(state))
                if set(rows) - set(plan):
                    raise ValueError("Existing trial lies outside the frozen matrix")
                if len(records) == N and Counter(case_source(c) for c, _ in records.values()) != {"miniF2F": 20, "Arena Final": 10}:
                    raise ValueError("Case source counts differ from the frozen split")
                ready = [cell for cell in plan if cell not in rows and cell not in inflight.values()]
                if ready and not stop and time.monotonic() >= next_check:
                    status = rate_limits()
                    checks.append(status)
                    save(checks_file, checks)
                    next_check = time.monotonic() + 60
                    if status.get("ordinary_usage_allowed") is False or any(
                        isinstance(w["usedPercent"], (int, float)) and w["usedPercent"] >= 100
                        for w in status.get("windows", [])
                    ):
                        stop = "account_rate_limit"
                capacity = min(workers, 1 if not rows else workers) - len(inflight)
                if not stop:
                    for key, model, arm in ready[:max(0, capacity)]:
                        case, case_hash = records[key]
                        future = pool.submit(trial, root, case, case_hash, model, arm)
                        inflight[future] = (key, model, arm)
                complete = len(rows) == N * len(CELLS)
                mapping = publish(root, records, rows, finished=complete or bool(stop and not inflight))
                save(root / "progress.json", {"updated": now(), "cases": len(records), "active": len(inflight),
                     "completed": len(rows), "statuses": dict(Counter(row["status"] for row in rows.values())),
                     "blind": len(mapping), "stop": stop, "complete": complete})
                if not inflight:
                    if complete or stop:
                        return stop
                    time.sleep(4)
                    continue
                done, _ = wait(inflight, timeout=4, return_when=FIRST_COMPLETED)
                for future in done:
                    identity = inflight.pop(future)
                    row = future.result()
                    rows[identity] = row
                    if row["status"] == "infrastructure_error":
                        consecutive_errors += 1
                        if len(rows) == 1 or consecutive_errors >= 3 or set(row["service_errors"]) & {"auth", "quota", "model", "permissions"}:
                            stop = "service_block"
                    else:
                        consecutive_errors = 0


def grade_files(root, packets):
    grades = {}
    for path in (root / "grades").glob("*.json"):
        obj = load(path)
        booleans = ("location", "diagnosis", "repair")
        if (set(obj) != GRADE or obj["blind_id"] != path.stem or path.stem not in packets
                or any(type(obj[key]) is not bool for key in booleans)
                or not isinstance(obj["justification"], str) or not obj["justification"].strip()):
            raise ValueError(f"Invalid grade contract: {path.name}")
        grades[path.stem] = obj | {"strict": all(obj[key] for key in booleans)}
    return grades


def verify_artifacts(root, records, rows, mapping):
    expected = {(key, model, arm) for key in records for model, arm in CELLS}
    if set(rows) - expected:
        raise ValueError("Unexpected trial identity")
    queue = {tuple(item["cell"]): item["blind_id"] for item in mapping}
    if len(queue) != len(mapping) or len(set(queue.values())) != len(mapping):
        raise ValueError("Blind mapping contains a duplicate")
    if set(queue) - set(rows):
        raise ValueError("Orphan blind mapping")
    launch_ids, thread_ids = set(), set()
    for identity, row in rows.items():
        key, model, arm = identity
        case, case_hash = records[key]
        out = folder(root, *identity)
        stdin = (out / "prompt.txt").read_bytes()
        if stdin != prompt(case, arm) or row["case_sha256"] != case_hash or row["prompt_sha256"] != digest(stdin):
            raise ValueError(f"Actual prompt bytes or case hash differ from the frozen case: {identity}")
        if row["id"] != case["id"] or row["source"] != case["source"]:
            raise ValueError(f"Case identity differs from the frozen case: {identity}")
        if row["command"] != command(model) or row["requested_effort"] != EFFORT:
            raise ValueError(f"CLI settings differ: {identity}")
        prefix = (INSTRUCTION + "\n\n" + case["common"] + "\n\n").encode()
        if not stdin.startswith(prefix) or stdin[len(prefix):] != case[arm].encode():
            raise ValueError(f"Representation swap is not byte-exact: {identity}")
        if row["launch_id"] in launch_ids:
            raise ValueError("A CLI launch ID was reused")
        launch_ids.add(row["launch_id"])
        if set(row.get("thread_id_sha256", [])) & thread_ids:
            raise ValueError("A model thread was reused")
        thread_ids.update(row.get("thread_id_sha256", []))
        if row["status"] not in RESPONSE_STATUSES:
            continue
        raw = row["public_output"]
        answer_hash = digest(raw.encode()) if raw is not None else None
        if row["answer_sha256"] != answer_hash or row["answer"] != normalized_answer(raw):
            raise ValueError(f"Stored answer changed: {identity}")
        if row["tool_count"] or row["exit_code"] != 0 or len(row["thread_id_sha256"]) != 1:
            raise ValueError(f"Successful response lacks a single fresh tool-free CLI thread: {identity}")
        if row.get("active_model") not in (None, model):
            raise ValueError(f"CLI reported a different model ID: {identity}")
        invocation = load(out / "invocation.json")
        if invocation["launch_id"] != row["launch_id"] or not isinstance(invocation["pid"], int):
            raise ValueError(f"Missing CLI process receipt: {identity}")
    packets = {}
    identities = {item["blind_id"]: tuple(item["cell"]) for item in mapping}
    for path in (root / "blind").glob("*.json"):
        opaque = path.stem
        if opaque not in identities or not re.fullmatch(r"[0-9a-f]{32}", opaque):
            raise ValueError("Untracked blind packet")
        identity = identities[opaque]
        case = records[identity[0]][0]
        packet = load(path)
        equivalence = case.get("equivalence", "The paired attempted proofs were prepared to contain the same substantive error.")
        if packet != {"blind_id": opaque, "id": case["id"], "answer": rows[identity]["answer"],
                       "rubric": case["rubric"], "common": case["common"], "equivalence": equivalence}:
            raise ValueError(f"Blind packet differs from original answer or frozen rubric: {opaque}")
        packets[opaque] = packet
    return expected, queue, packets, len(thread_ids)


def match(scores, keys, model, outcome):
    pair = Counter((a[outcome], b[outcome]) for key in keys
                   if (a := scores.get((key, model, "lean"))) is not None
                   and (b := scores.get((key, model, "english"))) is not None)
    gain, loss = pair[False, True], pair[True, False]
    n = sum(pair.values())
    discordant = gain + loss
    p = min(1.0, 2 * sum(comb(discordant, k) for k in range(min(gain, loss) + 1)) / 2**discordant)
    return {"paired": n, "planned": len(keys), "gain": gain, "loss": loss, "both": pair[True, True],
            "neither": pair[False, False], "delta": (gain - loss) / n if n else None,
            "exact_mcnemar_p": p if n else None}


def proportions(scores, keys, model, arm):
    selected = [scores[(key, model, arm)] for key in keys if (key, model, arm) in scores]
    return {"n": len(selected), "planned": len(keys)} | {
        name: sum(row[name] for row in selected) for name in OUTCOMES}


def percent(numerator, denominator):
    fraction = f"{numerator}/{denominator}"
    return f"{fraction} ({numerator / denominator:.1%})" if denominator else fraction


def render(summary):
    metric = {"strict": "세 항목 모두", "location": "오류 단계", "diagnosis": "오류 원인", "repair": "국소 수정"}
    term = {"lean": "Lean", "english": "영어"}
    run = summary["counts"]
    comparisons = []
    for row in summary["paired"]:
        if row["outcome"] == "strict" and row["delta"] is not None:
            comparisons.append(f"{row['model']} {row['delta'] * 100:+.1f}%p")
    lines = [
        "# 30문제 오류 진단·수정 실험", "",
        "같은 수학적 오류가 들어간 Lean 증명과 영어 증명을 읽고, 모델이 오류 단계와 원인을 짚어 국소적으로 수정할 수 있는지 비교했다. miniF2F 20문제와 Arena Final 10문제에서 모델 세 종류의 두 입력 조건을 정리별로 짝지었다. 공통 가정, 지시문, 응답 스키마는 고정했고, 각 입력에는 해당 조건의 번호가 붙은 증명 시도만 넣었다.",
        "", f"세 항목을 모두 충족한 비율의 영어−Lean 차이는 {', '.join(comparisons)}였다.",
        "", "## 모델·입력별 성적", "",
        "주지표는 단계 식별, 원인 설명, 정당한 국소 수정 세 항목을 모두 충족한 비율이다. 한 명의 검토자가 모델과 입력 조건의 메타데이터를 가린 답안을 항목별로 판정했다.", "",
        "| 모델 | 입력 | 세 항목 모두 | 오류 단계 | 오류 원인 | 국소 수정 |",
        "| --- | --- | ---: | ---: | ---: | ---: |",
    ]
    for row in summary["cells"]:
        lines.append("| " + " | ".join([row["model"], term[row["arm"]]] +
                                         [percent(row[k], row["n"]) for k in OUTCOMES]) + " |")
    lines += [
        "", "## 같은 정리 안에서 영어 입력의 변화", "",
        "향상은 Lean에서 실패하고 영어에서 통과한 쌍, 하락은 Lean에서 통과하고 영어에서 실패한 쌍이다. 차이는 `(향상 − 하락) ÷ 유효 대응쌍`으로 계산했다. 양측 정확 McNemar 검정은 판정이 달라진 쌍에서 향상과 하락의 균형을 비교한다. 항목별 p값은 다중비교 보정 없이 탐색적으로 제시했다.", "",
        "| 모델 | 지표 | 유효/계획 쌍 | 향상 | 하락 | 둘 다 통과 | 둘 다 실패 | 영어−Lean | 정확 p값 |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for row in summary["paired"]:
        delta = f"{row['delta'] * 100:+.1f}%p" if row["delta"] is not None else "—"
        pvalue = f"{row['exact_mcnemar_p']:.4f}" if row["exact_mcnemar_p"] is not None else "—"
        lines.append(f"| {row['model']} | {metric[row['outcome']]} | {row['paired']}/{row['planned']} | "
                     f"{row['gain']} | {row['loss']} | {row['both']} | {row['neither']} | {delta} | {pvalue} |")
    lines += [
        "", "## 출처별 세 항목 동시 충족", "",
        "| 출처 | 모델 | Lean | 영어 | 유효/계획 쌍 | 향상 | 하락 | 영어−Lean |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for row in summary["sources"]:
        lean, english = row["lean"], row["english"]
        delta = f"{row['delta'] * 100:+.1f}%p" if row["delta"] is not None else "—"
        lines.append(f"| {row['source']} | {row['model']} | {percent(lean['strict'], lean['n'])} | "
                     f"{percent(english['strict'], english['n'])} | {row['paired']}/{row['planned']} | "
                     f"{row['gain']} | {row['loss']} | {delta} |")
    lines += [
        "", "## 실행과 검증", "",
        f"- 고정 조합 {run['planned']}개에서 CLI 프로세스 시작 {run['invocations']}건, 고유 세션 해시 {run['unique_threads']}개, 재사용한 시행 0건을 확인했다. 실제 프롬프트 바이트, 정리 ID, 문항 해시를 대조했고 모델 간 동일 입력 및 조건 간 증명 본문만 교체되는 것을 검증했다.",
        f"- {summary['codex_version']}에서 요청 추론 설정은 모두 `medium`이었다. 각 응답은 새 임시 작업 디렉터리의 독립 일회성 CLI 실행으로 수집했다. 도구 호출 {run['tools']}건, 활성 모델명이 CLI 이벤트에 표시된 시행 {run['active_model_reported']}건이었다.",
        f"- 응답 형식 오류 {run['invalid_response']}건, 빈 응답 {run['empty_response']}건, 인프라 실패·손실 {run['infrastructure']}건, 도구 규약 위반 {run['tool_violation']}건, 블라인드 패킷 {run['packets']}건, 판정 {run['grades']}건이었다. 응답이 있는 시행을 평가 분모에 포함했고 인프라 실패·손실 및 도구 규약 위반은 유효 대응쌍에서 제외한다.",
        "- 각 답안에 고유한 무작위 ID를 부여했다. 패킷은 모델·입력 조합별로 하나씩 골라 순서를 섞어 게시했다. 답변 자체에 Lean 표현이 들어갈 수 있어 검토자가 입력 조건을 추정할 가능성은 남는다.",
        "- 정리는 오류와 수정 근거를 두 입력으로 표현할 수 있는지를 기준으로 선정했다. 각 조합에서 응답을 한 번만 받았고 단일 검토자가 판정했으므로, 이 사례 집합에 대한 비교로 해석한다.",
        "", "수집은 `python3 experiments/week10/diagnosis30/run.py run --workers 5`, 재집계는 `python3 experiments/week10/diagnosis30/run.py report`로 실행한다. 러너는 실제 프롬프트와 모델 응답, 도구 이벤트의 분류, 사용량, 소요 시간, 입력 및 응답 해시를 로컬에 보관한다.",
    ]
    if run["configuration_rejections"]:
        lines.insert(-2, f"- 초기 CLI 설정 오류 {run['configuration_rejections']}건은 세션 시작 전에 확인되었다. 오류 기록을 보관했으며 해당 조합의 유일한 모델 시행은 설정을 고친 뒤 시작했다.")
    if weekly := summary["weekly_usage_percent"]:
        lines.insert(-2, f"- 실행 중 조회한 계정의 주간 사용률은 {min(weekly):g}–{max(weekly):g}%였다.")
    if summary["grading_qa_available"]:
        lines[-2:-2] = [
            "", "## 채점과 표현 대응에서 검토할 사례", "",
            "검토자는 일부 답변에서 구체적인 오류 진단의 범위와 답변 내부의 모순을 어떻게 처리할지 경계 사례로 기록했다. 표현 대응에서는 `minif2f/mathd_algebra_267`의 분모 역할 지정, `minif2f/amc12_2001_p2`의 덧셈 교환법칙을 암묵적으로 허용할 여지, `arena/F053`의 연쇄법칙을 암묵적으로 읽을 여지를 지적했다. 위 수치는 모든 문항과 검토자의 원래 판정을 포함한다.",
        ]
    return "\n".join(lines) + "\n"


def report(root):
    records = cases()
    rows = results_on_disk(root)
    mapping_file = root / "private" / "blind-map.json"
    mapping = load(mapping_file) if mapping_file.exists() else []
    expected, queue, packets, unique_threads = verify_artifacts(root, records, rows, mapping)
    grades = grade_files(root, packets)
    scores = {cell: grades[opaque] for cell, opaque in queue.items() if opaque in grades}
    statuses = Counter(row["status"] for row in rows.values())
    planned = N * len(CELLS)
    invocations = sum((folder(root, *cell) / "invocation.json").exists() for cell in rows)
    rejections = 0
    for rejected in (root / "private" / "rejected-starts").glob("*/configuration-error.json"):
        failed = load(rejected.parent / "cli" / "result.json")
        if not load(rejected).get("no_model_thread") or failed["thread_id_sha256"] or failed["events"] or failed["usage"]:
            raise ValueError("Rejected start has model-thread evidence")
        rejections += 1
    counts = {"planned": planned, "published_cases": len(records), "recorded_cells": len(rows),
              "invocations": invocations, "unique_threads": unique_threads, "packets": len(packets),
              "grades": len(grades), "infrastructure": statuses["infrastructure_error"] + statuses["infrastructure_loss"],
              "tool_violation": statuses["tool_violation"], "invalid_response": statuses["invalid_response"],
              "empty_response": statuses["empty_response"], "tools": sum(row.get("tool_count", 0) for row in rows.values()),
              "active_model_reported": sum(row.get("active_model") is not None for row in rows.values()),
              "configuration_rejections": rejections}
    keys = list(records)
    sources = []
    for source in ("miniF2F", "Arena Final"):
        subset = [key for key in keys if case_source(records[key][0]) == source]
        for model in MODELS:
            descriptive = match(scores, subset, model, "strict")
            del descriptive["exact_mcnemar_p"]
            sources.append({"source": source, "model": model, **descriptive,
                            **{arm: proportions(scores, subset, model, arm) for arm in ARMS}})
    runner = root / "private" / "runner.json"
    rate_file = root / "private" / "limits.json"
    rate_checks = load(rate_file) if rate_file.exists() else []
    weekly = [window["usedPercent"] for check in rate_checks for window in check.get("windows", [])
              if window["windowDurationMins"] == 10080 and isinstance(window["usedPercent"], (int, float))]
    summary = {"counts": counts, "statuses": dict(statuses),
               "codex_version": load(runner)["codex_version"] if runner.exists() else None,
               "weekly_usage_percent": weekly,
               "grading_qa_available": (root / "grading-qa.md").exists(),
               "cells": [{"model": model, "arm": arm, **proportions(scores, keys, model, arm)} for model, arm in CELLS],
               "paired": [{"model": model, "outcome": outcome, **match(scores, keys, model, outcome)}
                          for model, outcome in product(MODELS, OUTCOMES)], "sources": sources}
    summary["verified_complete"] = (len(records) == N and set(rows) == expected and invocations == planned
                                    and unique_threads == planned and len(grades) == planned and not counts["tools"]
                                    and Counter(case_source(case) for case, _ in records.values())
                                    == {"miniF2F": 20, "Arena Final": 10})
    save(root / "summary.json", summary)
    if not summary["verified_complete"]:
        print(json.dumps(counts, ensure_ascii=False), flush=True)
        return 2
    atomic(HERE / "REPORT.ko.md", render(summary).encode())
    print(f"Verified {planned} fresh trials, {len(packets)} blind packets and {len(grades)} grades", flush=True)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("run", "report", "limits"))
    parser.add_argument("--workers", type=int, choices=range(1, 7), default=5)
    args = parser.parse_args()
    if args.mode == "limits":
        print(json.dumps(rate_limits(), indent=2))
        return 0
    if args.mode == "run":
        stop = execute(ROOT, args.workers)
        if stop:
            print(f"Runner paused: {stop}", flush=True)
            return 2
        return 0
    return report(ROOT)


if __name__ == "__main__":
    raise SystemExit(main())
