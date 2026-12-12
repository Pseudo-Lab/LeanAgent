"""Fresh Codex processes for a blocked, one-response Lean pilot."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[3] / "metrics/week10/one-shot-142"
MODELS = ["gpt-6-luna", "gpt-6-sol", "gpt-6-astra"]
CONDITIONS = ["S1", "S2", "S3", "S4"]
SCHEMA = {"type": "object", "properties": {"proof": {"type": "string"}},
          "required": ["proof"], "additionalProperties": False}
LEAN = threading.Semaphore(1)
DISABLED = "shell_tool unified_exec apps plugins multi_agent multi_agent_v2 hooks image_generation view_image sleep_tool skill_mcp_dependency_install tool_suggest memories".split()


def load(path):
    return json.loads(path.read_text())


def save(path, obj):
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as tmp:
        json.dump(obj, tmp, ensure_ascii=False, indent=2)
        tmp.write("\n")
    os.replace(tmp.name, path)


def digest(value):
    return hashlib.sha256(value.encode()).hexdigest()


def prompt(c, condition):
    instruction = ("Find and repair the error in the provided draft proof." if condition in ("S1", "S3")
                   else "Provide the final proof using the provided draft proof.")
    body = c["prompt_context"] + "\n" + c["prefix"] + c["draft"] + c["suffix"]
    errors = "\n\nLean diagnostics:\n" + "\n".join(c["diagnostics"]) if condition in ("S3", "S4") else ""
    return instruction + "\nReturn only the full by proof in the proof field. Work without tools.\n\n" + body + errors


def trial(root, path, model, condition, arm):
    c = load(path)
    out = root / "trials" / path.parent.name / model / condition / arm
    request = prompt(c, condition)
    case_hash = hashlib.sha256(path.read_bytes()).hexdigest()
    if arm == "sketch":
        companion = load(root / "nl" / (path.parent.name + ".json"))
        if (companion["case_key"], companion["id"], companion["case_sha256"]) != (path.parent.name, c["id"], case_hash):
            raise ValueError("companion identity mismatch")
        request += "\n\nProof sketch:\n" + companion["text"]
    out.parent.mkdir(parents=True, exist_ok=True)
    out.mkdir()
    (out / "prompt.txt").write_text(request)
    cmd = ["codex", "-a", "never", "exec", "--ephemeral", "--ignore-user-config", "--ignore-rules",
           "--skip-git-repo-check", "-s", "read-only", "-m", model, "-c", 'model_reasoning_effort="medium"',
           "-c", 'web_search="disabled"', "-c", "project_doc_max_bytes=0", "--enable", "skip_host_skill_discovery"]
    for feature in DISABLED:
        cmd.extend(["--disable", feature])
    cmd.extend(["--json", "--output-schema", "schema.json", "-"])
    r = dict(id=c["id"], case=path.parent.name, case_sha256=case_hash, presentation=arm, effort="medium", kind=c["kind"],
             source=c["source"], requested_model=model, active_model=None, condition=condition, command=cmd,
             prompt_sha256=digest(request), started=datetime.now(timezone.utc).isoformat(), tool_counts={},
             usage=None, status="reserved")
    save(out / "result.json", r)
    started = time.monotonic()
    try:
        with tempfile.TemporaryDirectory() as work:
            save(Path(work) / "schema.json", SCHEMA)
            with subprocess.Popen(cmd, cwd=work, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as process:
                save(out / "invocation.json", {"pid": process.pid, "started": r["started"]})
                try:
                    stdout, _ = process.communicate(request, timeout=1200)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.communicate()
                    r.update(model_exit_code=process.returncode)
                    raise
                p = subprocess.CompletedProcess(cmd, process.returncode, stdout)
        r.update(model_exit_code=p.returncode, model_seconds=round(time.monotonic()-started, 3))
        counts = Counter()
        notices = []
        messages = []
        errors = []
        for line in p.stdout.splitlines():
            e = json.loads(line)
            t = e.get("type")
            if t not in ("item.started", "item.completed", "item.updated"):
                r.setdefault("event_types", []).append(t)
            if t == "turn.completed":
                r["usage"] = e.get("usage")
            if t in ("turn.started", "turn.completed", "thread.started") and isinstance(e.get("model"), str):
                r["active_model"] = e["model"]
            if t in ("error", "turn.failed"):
                errors.append(str(e.get("message") or e.get("error", {}).get("message", "")))
            item = e.get("item", {})
            typ = item.get("type")
            if t == "item.completed":
                if typ == "agent_message":
                    messages.append(item["text"])
                elif typ == "error":
                    notice = item.get("message", "")
                    notices.append(re.split(r"(?:https?|wss?)://|[Aa]uthorization:|Bearer ", notice)[0][:500])
                elif typ not in ("reasoning", "error", "plan_update", "todo_list"):
                    counts[typ or "unknown"] += 1
        r["cli_notices"] = notices
        r["tool_counts"] = dict(counts)
        r["tool_count"] = sum(counts.values())
        r["public_output"] = messages[-1] if messages else None
        r["status"] = "infrastructure_error"
        if errors:
            # Omit URLs, auth material and transport headers from public evidence.
            r["service_errors"] = [re.split(r'(?:https?|wss?)://|[Aa]uthorization:|Bearer ', s)[0][:500] for s in errors]
        if p.returncode == 0 and messages and "turn.completed" in r.get("event_types",[]) and "turn.failed" not in r["event_types"]:
            r["status"] = "tool_violation" if counts else "submitted"
    except (OSError, subprocess.TimeoutExpired, ValueError) as exc:
        r.update(status="grader_error" if r["status"] == "submitted" else "infrastructure_error", exception=type(exc).__name__)
    save(out / "result.json", r)
    save(out / "submission.json", r)
    print(path.parent.name, model, condition, r["status"], flush=True)


    return r

def exclusions():
    registry = ROOT / "exclusions.json"
    return load(registry) if registry.is_file() else {}


def admitted(path, registry):
    sha = hashlib.sha256(path.read_bytes()).hexdigest()
    if sha in registry:
        return False
    for item in registry.values():
        if item["id"] == load(path)["id"]:
            if path.parent.name != item["replacement_key"]:
                return False
            if item.get("approved_sha256") and sha != item["approved_sha256"]:
                raise ValueError("Approved case hash changed: " + path.parent.name)
    return True

def main():
    import fcntl
    import shutil
    from concurrent.futures import wait, FIRST_COMPLETED
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=8, choices=range(1,11))
    ap.add_argument("--idle-limit", type=int, default=600)
    args = ap.parse_args()
    lock = (ROOT / ".matrix.lock").open("a")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        return 75
    ids = {json.loads(line)["id"] for line in (Path(__file__).parents[1]/"data/combined-142/problems.jsonl").read_text().splitlines()}
    assert len(ids) == 142
    inflight = {}
    last = time.monotonic()
    stop = ""
    seen = {tuple(p.relative_to(ROOT/"trials").parts) for p in (ROOT/"trials").glob("*/*/*/*") if p.is_dir()}
    save(ROOT/"runtime.json",dict(codex_version=subprocess.check_output(["codex","--version"],text=True).strip(),models=MODELS,conditions=CONDITIONS,schema=SCHEMA,workers=args.workers,effort="medium"))
    failures = 0
    healthy = any((ROOT/"trials").glob("*/*/*/*/submission.json"))
    with ThreadPoolExecutor(args.workers) as pool:
        while True:
            paths = sorted((ROOT/"cases").glob("*/case.json"))
            registry = exclusions()
            paths = [p for p in paths if admitted(p, registry)]
            case_ids = [load(p)["id"] for p in paths]
            assert set(case_ids) <= ids and len(set(case_ids)) == len(case_ids)
            for i,p in itertools.product(range(24), paths):
                offset = int(digest(p.parent.name)[:8],16)
                j = i//2
                model = MODELS[(j+offset)%3]
                condition = CONDITIONS[(j//3+j%3+offset)%4]
                arm = ("formal","sketch")[(i+offset)%2]
                key = p.parent.name,model,condition,arm
                if stop or len(inflight) >= (args.workers if healthy else 1):
                    break
                if key in seen or (arm=="sketch" and not (ROOT/"nl"/(key[0]+".json")).exists()):
                    continue
                if shutil.disk_usage(ROOT).free < 3*1024**3:
                    stop = "disk_low"
                    break
                seen.add(key)
                inflight[pool.submit(trial,ROOT,p,model,condition,arm)] = key
                last = time.monotonic()
            save(ROOT/"progress.json",dict(cases=len(paths),claimed=len(seen),active=len(inflight),stop=stop,updated=time.time()))
            if inflight:
                done,_ = wait(inflight,timeout=20,return_when=FIRST_COMPLETED)
                for f in done:
                    inflight.pop(f)
                    result = f.result()
                    if result["status"] == "infrastructure_error":
                        failures += 1
                        if failures>=3 or not healthy or re.search(r"quota|usage limit|rate limit|unauthorized|authentication",str(result.get("service_errors",[])),re.I):
                            stop = "service_block"
                    else:
                        healthy=True
                        failures=0
            elif stop or sum(k[0] in {p.parent.name for p in paths} for k in seen)==3408 or time.monotonic()-last > args.idle_limit:
                final_status=stop or ("complete" if sum(k[0] in {p.parent.name for p in paths} for k in seen)==3408 else "inputs_idle")
                save(ROOT/"progress.json",dict(cases=len(paths),claimed=len(seen),active=0,stop=final_status,updated=time.time()))
                break
            else:
                time.sleep(5)

if __name__ == "__main__":
    raise SystemExit(main())
