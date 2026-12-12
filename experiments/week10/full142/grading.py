from matrix import ROOT, load, save, digest, LEAN, exclusions, admitted, prompt
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import collections
import threading
import shutil
from contextlib import contextmanager
import fcntl
import json
import os
import re
import subprocess
import time

def wait_for_space():
    while shutil.disk_usage(ROOT).free<3*1024**3:
        time.sleep(5)

@contextmanager
def lean_slot():
    with (ROOT/".lean-memory.lock").open("a") as lock:
        while True:
            wait_for_space()
            exclusive=shutil.disk_usage(ROOT).free<6*1024**3
            fcntl.flock(lock,fcntl.LOCK_EX if exclusive else fcntl.LOCK_SH)
            free=shutil.disk_usage(ROOT).free
            if free>=3*1024**3 and (exclusive or free>=6*1024**3):
                break
            fcntl.flock(lock,fcntl.LOCK_UN)
        yield

def guard_source(c, proof):
    support = (Path(__file__).parents[1]/"oneshot/Guard.lean").read_text()
    version = re.search(r"/v4\.(\d+)\.", c["lean_argv"][0])
    if version and int(version[1]) < 25:
        support = support.replace("private meta ", "private ")
    vp = c["verify_prefix"]
    if not vp.endswith(c["prefix"]):
        raise ValueError("prefix mismatch")
    imports = list(re.finditer(r"^(?:(?:public|meta) )*import [^\n]*$", vp, re.M))
    cut = imports[-1].end() if imports else 0
    guard_import = "public meta import Lean" if re.search(r"^module$", vp, re.M) else "import Lean"
    guard = (vp[:cut] + "\n" + guard_import + "\n" + support + vp[cut:] + "by\n  repair_guard "
             + json.dumps(proof, ensure_ascii=False) + "\n  sorry" + c["verify_suffix"])
    return guard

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
        guard = guard_source(c,proof)
        with LEAN, lean_slot():
            env = os.environ | c.get("env", {})
            try:
                checked = subprocess.run(c["lean_argv"], cwd=c["cwd"], env=env, input=guard, text=True, capture_output=True, timeout=180)
            except subprocess.TimeoutExpired:
                return {"status":"grader_error","stage":"guard","exception":"TimeoutExpired","timeout_seconds":180}
            if "REPAIR_GUARD_OK" not in checked.stdout or checked.returncode:
                failure = [json.loads(line)["data"] for line in checked.stdout.splitlines()
                           if json.loads(line).get("severity") == "error"]
                if any("repair guard:" in error for error in failure):
                    return {"status": "proof_policy", "guard_exit_code": checked.returncode, "errors": failure}
                return {"status": "grader_error", "guard_exit_code": checked.returncode, "errors": failure}
            wait_for_space()
            try:
                proc = subprocess.run(c["lean_argv"], cwd=c["cwd"], env=env, input=source,
                                      text=True, capture_output=True, timeout=180)
            except subprocess.TimeoutExpired:
                return {"status":"grader_error","stage":"lean","exception":"TimeoutExpired","timeout_seconds":180,
                        "source_sha256":digest(source),"guard_exit_code":checked.returncode,"lean_exit_code":None}
    return audit_source(c,source,proc,cached)

def audit_source(c,source,proc,cached):
    msgs = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
    audit = re.compile("'" + re.escape(c["audit_name"]) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
    hits = [m for msg in msgs if msg.get("severity") == "information" and (m := audit.fullmatch(msg["data"]))]
    axioms = [x.strip() for x in (hits[0][1] or "").split(",") if x.strip()] if len(hits) == 1 else None
    errors = [m["data"] for m in msgs if m.get("severity") == "error"]
    status = "lean_error" if errors else "grader_error"
    if proc.returncode == 0 and not errors and axioms is not None:
        status = "passed" if set(axioms) <= set(c["allowed_axioms"]) else "axiom_policy"
    return dict(status=status, cached_stage=cached, source_sha256=digest(source), lean_exit_code=proc.returncode, axioms=axioms, errors=errors)


def recovered(r):
    events=r.get("event_types",[])
    return (r["status"]=="infrastructure_error" and r.get("model_exit_code")==0 and r.get("public_output")
            and not r.get("tool_count") and "turn.completed" in events and "turn.failed" not in events)

def score(path, fast=False):
    r = load(path)
    if recovered(r):
        r["status"]="submitted"
        r["recovered_transport"]=True
    if r["status"] != "submitted":
        return
    folder = ROOT/"cases"/r["case"]
    if not admitted(folder/"case.json",exclusions()):
        return
    case = load(folder/"case.json")
    assert digest((folder/"case.json").read_text()) == r["case_sha256"]
    grading_hash = r["case_sha256"]
    for sha, alias in exclusions().items():
        if alias.get("original_sha256") == grading_hash:
            replacement=ROOT/"cases"/alias["grade_key"]
            corrected=load(replacement/"case.json")
            assert digest((replacement/"case.json").read_text()) == sha
            assert {k for k in set(case)|set(corrected) if case.get(k)!=corrected.get(k)} == {"audit_name"}
            request=prompt(corrected,r["condition"])
            if r["presentation"]=="sketch":
                nl=load(ROOT/"nl"/(alias["grade_key"]+".json"))
                assert (nl["id"],nl["case_key"],nl["case_sha256"]) == (r["id"],alias["grade_key"],sha)
                request+="\n\nProof sketch:\n"+nl["text"]
            assert request == path.with_name("prompt.txt").read_text()
            folder,case,grading_hash=replacement,corrected,sha
            r.update(grading_alias=alias["grade_key"],grading_sha256=sha)
    try:
        proof = json.loads(r["public_output"])["proof"].strip()
    except (KeyError,ValueError,TypeError,AttributeError):
        r["status"]="invalid_response"
    else:
        cache = ROOT/"grades"/grading_hash/(digest(proof)+".json")
        cache.parent.mkdir(parents=True,exist_ok=True)
        started = time.monotonic()
        original_error=path.with_name("first-grader-error.json")
        require_direct=original_error.exists() and load(original_error).get("exception")=="TimeoutExpired"
        if require_direct and fast:
            return
        cached=load(cache) if cache.exists() and not require_direct else None
        if cached and (cached.get("verifier")!="lean_frontend_import_snapshot" or cached.get("fixed_limit_verified")):
            result=cached
        else:
            if fast:
                source=(case["verify_prefix"]+proof+case["verify_suffix"]).encode()
                if proof.startswith("by") and len(proof.encode())<=100000 and not any(source==(folder/(stage+".lean")).read_bytes() for stage in ("clean","draft","restored")):
                    return
            try:
                result=grade(case,proof,folder)
            except (ValueError, OSError, subprocess.TimeoutExpired) as e:
                result={"status":"grader_error","exception":type(e).__name__}
            if result["status"]=="proof_policy" and any("<repair_body>:" in e for e in result.get("errors",[])):
                result["status"]="lean_syntax_error"
            if result["status"]!="grader_error":
                save(cache,result)
        if result["status"]=="grader_error":
            prior=load(path.with_name("result.json"))
            r["offline_grade_attempts"]=prior.get("offline_grade_attempts",0)+1
        r.update(result,grade_seconds=round(time.monotonic()-started,3),grade_reference=str(cache.relative_to(ROOT)) if result["status"]!="grader_error" and cache.exists() else None)
    if r["status"]=="grader_error":
        first=path.with_name("first-grader-error.json")
        if not first.exists():
            save(first,r)
    save(path.with_name("result.json"),r)

def main(fast=False):
    with (ROOT/(".fastgrade.lock" if fast else ".grade.lock")).open("a") as lock:
        try:
            fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError:
            return
        paths=sorted((ROOT/"trials").glob("*/*/*/*/submission.json"))
        groups=collections.defaultdict(list)
        for path in paths:
            sub=load(path)
            try:
                proof_key=digest(json.loads(sub["public_output"])["proof"].strip())
            except (KeyError,TypeError,ValueError,AttributeError):
                proof_key=str(path)
            groups[sub["case_sha256"],proof_key].append(path)
        # Keep byte-identical submissions together while grading independent proofs concurrently.
        # Reserve resources for publishers while they are building baseline evidence.
        final=ROOT/"final-summary.json"
        ready=final.exists() and load(final).get("admitted_count",0)>=58
        workers=2 if ready and not fast and shutil.disk_usage(ROOT).free>6*1024**3 else 1
        global LEAN
        LEAN=threading.Semaphore(workers)
        def grade_group(group):
            for p in group:
                result=load(p.with_name("result.json"))
                if result.get("serial_review"):
                    continue
                stale_alias=any(a.get("original_sha256")==result["case_sha256"] and result.get("grading_sha256")!=sha for sha,a in exclusions().items())
                retry=result["status"]=="grader_error" and result.get("exception")!="TimeoutExpired" and (fast or result.get("offline_grade_attempts",0)<2)
                legacy=result.get("verifier")=="lean_frontend_import_snapshot" and not result.get("fixed_limit_verified")
                if legacy or recovered(result) or stale_alias or result["status"]=="submitted" or retry:
                    score(p,fast)
        with ThreadPoolExecutor(workers) as pool:
            list(pool.map(grade_group,groups.values()))

if __name__=="__main__":
    import sys
    main("--cached-only" in sys.argv)
