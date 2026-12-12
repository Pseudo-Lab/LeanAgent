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

ROOT = Path(__file__).resolve().parents[3] / "metrics/week10/one-shot-pilot"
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


def grade(c, proof, folder=None):
    source = c["verify_prefix"] + proof + c["verify_suffix"]
    # Reuse a prepared Lean result only on a byte-exact complete source.
    cached = None
    for stage in ("clean", "draft", "restored"):
        if folder and (folder / f"{stage}.lean").read_bytes() == source.encode():
            if (folder / f"{stage}.result.json").exists():
                result = load(folder / f"{stage}.result.json")
            else:
                result = load(folder / "validation.json")["results"][stage]
            cached = stage
            break
    if cached:
        proc = subprocess.CompletedProcess(c["lean_argv"], result.get("returncode", result.get("exit_code")), result["stdout"])
    else:
        if len(proof.encode()) > 100000 or not proof.startswith("by"):
            return {"status": "proof_policy"}
        # Compile the guard in its own process. It parses the candidate as data.
        support = Path(__file__).with_name("Guard.lean").read_text()
        vp = c["verify_prefix"]
        if not vp.endswith(c["prefix"]):
            return {"status": "grader_error", "detail": "prefix mismatch"}
        imports = list(re.finditer(r"^(?:(?:public|meta) )*import [^\n]*$", vp, re.M))
        cut = imports[-1].end() if imports else 0
        guard_import = "public meta import Lean" if re.search(r"^module$", vp, re.M) else "import Lean"
        guard = (vp[:cut] + "\n" + guard_import + "\n" + support + vp[cut:] + "by\n  repair_guard "
                 + json.dumps(proof, ensure_ascii=False) + "\n  sorry" + c["verify_suffix"])
        with LEAN:
            env = os.environ | c.get("env", {})
            checked = subprocess.run(c["lean_argv"], cwd=c["cwd"], env=env, input=guard, text=True, capture_output=True, timeout=180)
            if "REPAIR_GUARD_OK" not in checked.stdout or checked.returncode:
                failure = [json.loads(line)["data"] for line in checked.stdout.splitlines()
                           if json.loads(line).get("severity") == "error"]
                if any("repair guard:" in error for error in failure):
                    return {"status": "proof_policy", "errors": failure}
                return {"status": "grader_error", "errors": failure}
            proc = subprocess.run(c["lean_argv"], cwd=c["cwd"], env=env, input=source,
                                  text=True, capture_output=True, timeout=180)
    msgs = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
    audit = re.compile("'" + re.escape(c["audit_name"]) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
    hits = [m for msg in msgs if msg.get("severity") == "information" and (m := audit.fullmatch(msg["data"]))]
    axioms = [x.strip() for x in (hits[0][1] or "").split(",") if x.strip()] if len(hits) == 1 else None
    errors = [m["data"] for m in msgs if m.get("severity") == "error"]
    status = "lean_error" if errors else "grader_error"
    if proc.returncode == 0 and not errors and axioms is not None:
        status = "passed" if set(axioms) <= set(c["allowed_axioms"]) else "axiom_policy"
    return dict(status=status, cached_stage=cached, source_sha256=digest(source), exit_code=proc.returncode, axioms=axioms, errors=errors)


def trial(root, path, model, condition):
    c = load(path)
    out = root / "trials" / path.parent.name / model / condition
    out.parent.mkdir(parents=True, exist_ok=True)
    try:
        out.mkdir()
    except FileExistsError:
        return
    request = prompt(c, condition)
    (out / "prompt.txt").write_text(request)
    cmd = ["codex", "-a", "never", "exec", "--ephemeral", "--ignore-user-config", "--ignore-rules",
           "--skip-git-repo-check", "-s", "read-only", "-m", model, "-c", 'model_reasoning_effort="medium"',
           "-c", 'web_search="disabled"', "-c", "project_doc_max_bytes=0", "--enable", "skip_host_skill_discovery"]
    for feature in DISABLED:
        cmd.extend(["--disable", feature])
    cmd.extend(["--json", "--output-schema", "schema.json", "-"])
    r = dict(id=c["id"], case=path.parent.name, case_sha256=digest(path.read_text()), kind=c["kind"],
             source=c["source"], requested_model=model, active_model=None, condition=condition, command=cmd,
             prompt_sha256=digest(request), started=datetime.now(timezone.utc).isoformat(), tool_counts={},
             usage=None, status="reserved")
    save(out / "result.json", r)
    started = time.monotonic()
    try:
        with tempfile.TemporaryDirectory() as work:
            save(Path(work) / "schema.json", SCHEMA)
            p = subprocess.run(cmd, input=request, cwd=work, text=True, capture_output=True, timeout=1200)
        r.update(exit_code=p.returncode, model_seconds=round(time.monotonic()-started, 3))
        counts = Counter()
        notices = []
        messages = []
        errors = []
        for line in p.stdout.splitlines():
            e = json.loads(line)
            t = e.get("type")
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
                    notices.append(re.split(r"https?://|[Aa]uthorization:|Bearer ", notice)[0][:500])
                elif typ not in ("reasoning", "error", "plan_update", "todo_list"):
                    counts[typ or "unknown"] += 1
        r["cli_notices"] = notices
        r["tool_counts"] = dict(counts)
        r["tool_count"] = sum(counts.values())
        r["public_output"] = messages[-1] if messages else None
        r["status"] = "infrastructure_error"
        if errors:
            # Omit URLs, auth material and transport headers from public evidence.
            r["service_errors"] = [re.split(r'https?://|[Aa]uthorization:|Bearer ', s)[0][:500] for s in errors]
        if p.returncode == 0 and messages:
            r["status"] = "tool_violation" if counts else "submitted"
    except (OSError, subprocess.TimeoutExpired, ValueError) as exc:
        r.update(status="grader_error" if r["status"] == "submitted" else "infrastructure_error", exception=type(exc).__name__)
    save(out / "result.json", r)
    print(path.parent.name, model, condition, r["status"], flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=ROOT)
    ap.add_argument("--workers", type=int, choices=range(1, 5), default=3)
    ap.add_argument("--cases", type=int, default=16)
    args = ap.parse_args()
    args.root.mkdir(parents=True, exist_ok=True)
    save(args.root / "runner.json", {"codex_version": subprocess.check_output(["codex", "--version"], text=True).strip(),
                                    "schema": SCHEMA, "models": MODELS, "effort": "medium", "workers": args.workers})
    seen = set()
    with ThreadPoolExecutor(args.workers) as pool:
        while len(seen) < args.cases:
            paths = sorted(set((args.root / "cases").glob("*/case.json")) - seen)
            if not paths:
                time.sleep(5)
                continue
            for path in paths[:args.cases-len(seen)]:
                offset = int(digest(path.parent.name)[:8], 16)
                cells = [(MODELS[(j+offset)%3], CONDITIONS[(i+j+offset)%4]) for i,j in itertools.product(range(4),range(3))]
                futures = [pool.submit(trial, args.root, path, m, s) for m, s in cells]
                for future in futures:
                    future.result()
                seen.add(path)
    from report import finalize
    finalize(args.root)


if __name__ == "__main__":
    main()
