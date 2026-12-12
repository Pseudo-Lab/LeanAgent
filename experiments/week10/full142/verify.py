"""Verify exact prompts, trial identities, and graded sources against preserved submissions."""
from matrix import ROOT, load, save, prompt, digest, exclusions, admitted, MODELS, CONDITIONS
from pathlib import Path
from collections import Counter
import json
import sys
import itertools

sys.path.insert(0,str(Path(__file__).parents[1]/"oneshot"))
from run import prompt as pilot_prompt

def main():
    counts=Counter()
    unique=set()
    registry=exclusions()
    terminal=Counter()
    for p in sorted((ROOT/"trials").glob("*/*/*/*/submission.json")):
        r=load(p)
        cp=ROOT/"cases"/r["case"]/"case.json"
        c=load(cp)
        assert r["case_sha256"]==digest(cp.read_text()) and c["id"]==r["id"]
        req=pilot_prompt(c,r["condition"])
        assert req==prompt(c,r["condition"])
        if r["presentation"]=="sketch":
            nl=load(ROOT/"nl"/(r["case"]+".json"))
            assert (nl["case_key"],nl["id"],nl["case_sha256"])==(r["case"],r["id"],r["case_sha256"])
            req+="\n\nProof sketch:\n"+nl["text"]
        assert req==p.with_name("prompt.txt").read_text() and digest(req)==r["prompt_sha256"]
        assert r["requested_model"] in MODELS and r["condition"] in CONDITIONS
        result=load(p.with_name("result.json"))
        if admitted(cp,registry):
            key=(r["id"],r["requested_model"],r["condition"],r["presentation"])
            assert key not in unique, key
            unique.add(key)
            terminal[result["status"]]+=1
        else:
            counts["excluded_submissions"]+=1
        assert p.with_name("invocation.json").exists()
        assert result["requested_model"]==r["requested_model"]
        assert result["effort"]=="medium"
        if "--complete" in sys.argv and result.get("verifier")=="lean_frontend_import_snapshot":
            assert result.get("fixed_limit_verified") and max(result["guard_batch_seconds"],result["source_batch_seconds"])<=180
        if result.get("verifier")=="lean_frontend_individual_deadline":
            assert result["fixed_limit_verified"] and result["guard_seconds_with_startup"]<=180
            if result.get("source_sha256"):
                assert result["source_seconds_with_startup"]<=180
        if result.get("grade_reference"):
            evidence=load(ROOT/result["grade_reference"])
            assert evidence["status"]==result["status"]
            if result.get("source_sha256"):
                assert evidence["source_sha256"]==result["source_sha256"]
        if result.get("grading_alias"):
            corrected=ROOT/"cases"/result["grading_alias"]/"case.json"
            assert digest(corrected.read_text())==result["grading_sha256"]
        assert r["public_output"]==result["public_output"]
        assert result.get("model_exit_code")==r.get("model_exit_code")
        if result.get("source_sha256"):
            proof=json.loads(r["public_output"])["proof"].strip()
            assert result["source_sha256"]==digest(c["verify_prefix"]+proof+c["verify_suffix"])
            counts["graded_sources_matched"]+=1
        counts["submission_prompts_matched"]+=1
    counts["unique_eligible_submissions"]=len(unique)
    if "--complete" in sys.argv:
        corpus=Path(__file__).parents[1]/"data/combined-142/problems.jsonl"
        ids=[json.loads(line)["id"] for line in corpus.read_text().splitlines()]
        assert unique==set(itertools.product(ids,MODELS,CONDITIONS,("formal","sketch"))) and len(unique)==3408
        assert not (set(terminal)&{"submitted","reserved"}),terminal
        assert sum(1 for _ in (ROOT/"trials").glob("*/*/*/*/invocation.json"))==counts["submission_prompts_matched"]
    save(ROOT/"audit.json",dict(counts)|{"terminal_snapshot":dict(terminal)})

if __name__=="__main__":
    main()
