"""Review preserved verifier failures serially at the pilot's original per-stage timeout."""
from contextlib import ExitStack
import fcntl
import json
import time
from matrix import ROOT, digest, load, save
from grading import grade

def main():
    with ExitStack() as locks:
        for name in (".grade.lock",".mini-grade.lock",".fastgrade.lock"):
            lock=locks.enter_context((ROOT/name).open("a"))
            fcntl.flock(lock,fcntl.LOCK_EX)
        checked=[]
        for p in sorted((ROOT/"trials").glob("*/*/*/*/result.json")):
            r=load(p)
            if r.get("serial_review"):
                previous=load(ROOT/r["serial_review"])
                checked.append({"result":str(p.relative_to(ROOT)),"status":r["status"],"seconds":previous["elapsed_seconds"]})
                continue
            first=p.with_name("first-grader-error.json")
            if r["status"]!="grader_error" and not first.exists(): continue
            if not first.exists():save(first,r)
            if not p.with_name("submission.json").exists():continue
            sub=load(p.with_name("submission.json"))
            proof=json.loads(sub["public_output"])["proof"].strip()
            key=r.get("grading_alias",r["case"])
            folder=ROOT/"cases"/key
            case=load(folder/"case.json")
            start=time.monotonic()
            outcome=grade(case,proof,folder)
            seconds=round(time.monotonic()-start,3)
            evidence=p.with_name("serial-verifier-review.json")
            record=dict(submitted_proof_sha256=digest(proof),grading_case_sha256=digest((folder/"case.json").read_text()),timeout_seconds_per_stage=180,elapsed_seconds=seconds,prior=r["status"],result=outcome)
            save(evidence,record)
            if outcome["status"]=="proof_policy" and any("<repair_body>:" in e for e in outcome.get("errors",[])):
                outcome["status"]="lean_syntax_error"
            for k in ("exception","stage","timeout_seconds","guard_exit_code","lean_exit_code","errors","source_sha256","axioms","cached_stage","grade_reference","verifier","source_batch_process_exit_code","guard_batch_process_exit_code"):
                r.pop(k,None)
            r.update(outcome,grade_reference=None,serial_review=str(evidence.relative_to(ROOT)))
            save(p,r)
            checked.append({"result":str(p.relative_to(ROOT)),"status":r["status"],"seconds":seconds})
            save(ROOT/"verifier-reviews.json",checked)
        save(ROOT/"verifier-reviews.json",checked)
if __name__=="__main__":
    main()
