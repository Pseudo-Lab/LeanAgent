"""Offline Lean grading and paired summaries. Never invokes a model."""
import argparse
from collections import Counter
import fcntl
import itertools
import json
import subprocess
from statistics import median
import time
from pathlib import Path

from run import ROOT, MODELS, CONDITIONS, digest, load, save, grade

SCORED = {"passed", "lean_syntax_error", "lean_error", "proof_policy", "axiom_policy", "invalid_response"}


def score(root, path, cache):
    r = load(path)
    if r["status"] == "proof_policy" and any("<repair_body>:" in e for e in r.get("errors", [])):
        r["status"] = "lean_syntax_error"
        save(path, r)
    if r.get("grade_version") == 1:
        if "model_exit_code" not in r:
            r["model_exit_code"] = load(path.with_name("submission.json")).get("exit_code")
            if r.get("source_sha256"):
                r["lean_exit_code"] = r["exit_code"]
            save(path, r)
        return r
    if r["status"] == "reserved":
        return r
    if r.get("public_output") is None:
        return r
    # Preserve the process-level observation before correcting the classification.
    original = path.with_name("submission.json")
    if not original.exists():
        save(original, r)
    r = load(original)
    r["model_exit_code"] = r.get("exit_code")
    counts = r["tool_counts"].copy()
    error_events = counts.pop("error", 0)
    if error_events:
        r["cli_error_items"] = error_events
    r.update(tool_counts=counts, tool_count=sum(counts.values()), grade_version=1)
    if r.get("exit_code") or counts:
        r["status"] = "tool_violation" if counts else "infrastructure_error"
    else:
        folder = root / "cases" / r["case"]
        c = load(folder / "case.json")
        try:
            proof = json.loads(r["public_output"])["proof"].strip()
        except (ValueError, TypeError, KeyError, AttributeError):
            r["status"] = "invalid_response"
        else:
            key = (r["case_sha256"], digest(proof))
            started = time.monotonic()
            if r["case_sha256"] != digest((folder / "case.json").read_text()):
                raise ValueError("Published case changed since submission")
            if key in cache:
                reference, result = cache[key]
                r["identical_grade"] = str(reference.relative_to(root))
            else:
                try:
                    result = grade(c, proof, folder)
                except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
                    result = {"status": "grader_error", "exception": type(exc).__name__}
                if result["status"] != "grader_error":
                    cache[key] = path, result
            if "exit_code" in result:
                r["lean_exit_code"] = result["exit_code"]
            r.update(result, grade_seconds=round(time.monotonic()-started, 3))
    if r["status"] == "proof_policy" and any("<repair_body>:" in e for e in r.get("errors", [])):
        r["status"] = "lean_syntax_error"
    save(path, r)
    return r


def report(root, rows):
    lines = ["# Lean 단회 증명 수정 파일럿", "",
             f"계획한 192개 셀 중 CLI 기록 {len(rows)}개, 공개 최종 응답 {sum(bool(r.get('public_output')) for r in rows)}개.",
             "판정 가능한 제출만 통과율 분모에 포함했다. 오류 진단은 S3·S4에 제공했다. S1·S3은 오류 수정을 명시했고 S2·S4는 초안으로 최종 증명을 작성하도록 요청했다.",
             "", "|모델|조건|구문 통과/평가|이름 통과/평가|타입 통과/평가|누락 통과/평가|전체 통과/평가|기타 셀|관측 도구 호출|",
             "|---|---|---:|---:|---:|---:|---:|---:|---:|"]
    stages = Counter()
    case_paths = sorted((root / "cases").glob("*/case.json"))
    for cp in case_paths:
        for stage in ("clean", "draft", "restored"):
            result_path = cp.parent / (stage + ".result.json")
            baseline = load(result_path) if result_path.exists() else load(cp.parent / "validation.json")["results"][stage]
            stages[stage] += baseline.get("returncode", baseline.get("exit_code")) == 0
    lines.insert(4, f"기준선 {len(case_paths)}문제의 실제 Lean 통과 수는 원본 {stages['clean']}, 손상 초안 {stages['draft']}, 복원본 {stages['restored']}였다.")
    def ratio(group):
        return f"{sum(r['status']=='passed' for r in group)}/{sum(r['status'] in SCORED for r in group)}"
    for model, condition in itertools.product(MODELS, CONDITIONS):
        group = [r for r in rows if (r["requested_model"],r["condition"]) == (model,condition)]
        ratios = [ratio([r for r in group if r["kind"]==k]) for k in ("syntax","name","type","omission")]
        lines.append("|"+"|".join([model,condition,*ratios,ratio(group),str(sum(r["status"] not in SCORED for r in group)),str(sum(r.get("tool_count",0) for r in group))])+"|")
    lines += ["", "|모델|전체 통과/평가|miniF2F 통과/평가|Final 통과/평가|입력 토큰 합|출력 토큰 합|CLI 시간 중앙값(초)|",
              "|---|---:|---:|---:|---:|---:|---:|"]
    for model in MODELS:
        group = [r for r in rows if r["requested_model"] == model]
        tokens = [str(sum((r.get("usage") or {}).get(k, 0) for r in group)) for k in ("input_tokens", "output_tokens")]
        times = [r["model_seconds"] for r in group if "model_seconds" in r]
        cells = [ratio(group)] + [ratio([r for r in group if r["source"] == source]) for source in ("miniF2F", "Final")]
        lines.append("|" + "|".join([model, *cells, *tokens, f"{median(times):.1f}" if times else "—"]) + "|")
    lines += ["", "같은 모델·문제에서 두 조건 모두 평가 가능한 쌍을 비교했다. ‘앞만’과 ‘뒤만’은 해당 조건만 통과한 문제 수다.",
              "", "|모델|앞 → 뒤|공통 평가|둘 다 통과|앞만|뒤만|둘 다 실패|","|---|---|---:|---:|---:|---:|---:|"]
    for model in MODELS:
        for a,b in itertools.combinations(CONDITIONS,2):
            def outcomes(cond):
                return {r["case"]:r["status"]=="passed" for r in rows if r["requested_model"]==model and r["condition"]==cond and r["status"] in SCORED}
            x,y = outcomes(a),outcomes(b)
            pairs = Counter((x[k],y[k]) for k in x.keys() & y.keys())
            vals = [sum(pairs.values()),pairs[True,True],pairs[True,False],pairs[False,True],pairs[False,False]]
            lines.append(f"|{model}|{a} → {b}|"+ "|".join(map(str,vals))+"|")
    lines.extend(["", "## 조건 비교", ""])
    for a, b, label in [("S1", "S3", "오류 수정 지시에 진단을 추가"), ("S2", "S4", "중립 지시에 진단을 추가"),
                        ("S2", "S1", "진단 없이 오류 수정을 명시"), ("S4", "S3", "진단과 함께 오류 수정을 명시")]:
        matched = {}
        for r in rows:
            if r["status"] in SCORED and r["condition"] in (a, b):
                matched.setdefault((r["case"], r["requested_model"]), {})[r["condition"]] = r["status"] == "passed"
        values = [v for v in matched.values() if len(v) == 2]
        improved = sum(v[b] and not v[a] for v in values)
        regressed = sum(v[a] and not v[b] for v in values)
        lines.append(f"- {label}했을 때({a} → {b}), {len(values)}쌍 중 실패에서 통과로 바뀐 쌍은 {improved}개, 통과에서 실패로 바뀐 쌍은 {regressed}개였다.")
    lines.extend(["", "한 문제를 세 모델이 각각 풀었고 각 셀에는 응답이 하나다. 이 수치는 선택한 파일럿 문제의 관측값이다."])
    lines.extend(["","## 판정 및 계측","",
                  "passed는 고정된 선언에서 Lean과 전이 공리 검사를 통과한 제출이다. lean_error는 컴파일 단계, lean_syntax_error는 증명 구문 분석 단계에서 거절된 제출이다. proof_policy에는 필수 by가 빠졌거나 금지된 구문을 쓴 응답이 포함된다.", ""])
    for status,n in sorted(Counter(r["status"] for r in rows).items()):
        lines.append(f"- {status} {n}건")
    lines += ["", f"사용량이 기록된 실행 {sum(r.get('usage') is not None for r in rows)}건. CLI 이벤트가 활성 모델명을 명시한 실행 {sum(bool(r.get('active_model')) for r in rows)}건. 표의 모델명은 CLI에 지정한 값이다.",
              "도구 수는 CLI JSON 이벤트에서 관측한 호출 수다. 각 셀의 prompt.txt와 result.json에 요청, 응답, 사용량 및 판정을 기록했다. submission.json은 오프라인 검증 전 기록이다."]
    (root/"report.ko.md").write_text("\n".join(lines)+"\n")


def finalize(root):
    with (root/".grading.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        paths = sorted((root/"trials").glob("*/*/*/result.json"))
        cache = {}
        for path in paths:
            r = load(path)
            if r.get("grade_version") == 1 and r.get("source_sha256"):
                proof = json.loads(r["public_output"])["proof"].strip()
                result = {k:r[k] for k in ("source_sha256","cached_stage","status","axioms","errors","exit_code") if k in r}
                cache[(r["case_sha256"],digest(proof))] = path,result
        report(root,[score(root,path,cache) for path in paths])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=ROOT)
    finalize(ap.parse_args().root)
