"""Rebuild a report using only durable public evidence and input manifests."""
from collections import Counter
from itertools import product
from pathlib import Path
from matrix import ROOT, CONDITIONS, MODELS, load, save, admitted, exclusions
import json
import sys
from statistics import median

SCORED={"passed","lean_error","lean_syntax_error","proof_policy","axiom_policy","invalid_response"}
ARMS=["formal","sketch"]
KINDS=["syntax","name","type","omission"]
def main():
    registry=exclusions()
    folders={p.parent.name:load(p) for p in sorted((ROOT/"cases").glob("*/case.json")) if admitted(p,registry)}
    assert len({c["id"] for c in folders.values()})==len(folders)
    ids={json.loads(s)["id"] for s in (Path(__file__).parents[1]/"data/combined-142/problems.jsonl").read_text().splitlines()}
    index={}
    excluded=Counter()
    examples={}
    policies=Counter()
    telemetry={m:[] for m in MODELS}
    for p in (ROOT/"trials").glob("*/*/*/*/result.json"):
        r=load(p)
        if r["case_sha256"] in registry or r["case"] not in folders:
            excluded[r["status"]]+=1
            continue
        key=(r["case"],r["requested_model"],r["condition"],r["presentation"])
        index[key]=r["status"]
        telemetry[r["requested_model"]].append(r)
        if r["status"]=="proof_policy":
            detail=(r.get("errors") or ["by 형식 또는 길이 제한"])[0]
            policies[detail]+=1
        examples.setdefault((r["kind"],r["status"]),p)
    actual=sum(1 for _ in (ROOT/"trials").glob("*/*/*/*/invocation.json"))
    missing_ids=sorted(ids-{c["id"] for c in folders.values()})
    missing_nl=sorted(k for k in folders if not (ROOT/"nl"/(k+".json")).exists())
    statuses=Counter(index.values())
    summary=dict(planned=3408,cli_processes=actual,excluded_statuses=excluded,admitted_cases=len(folders),missing_cases=missing_ids,missing_nl=missing_nl,statuses=statuses,unrecorded=3408-len(index))
    lines=["# Lean 단회 증명 수정 실험", "",f"142문제 × 3모델 × 4조건 × 2제시 방식으로 총 3,408셀을 계획했다. 새 CLI 프로세스는 {actual:,}개이며 품질 검사로 제외한 기록은 {sum(excluded.values())}개다. 허용된 사례 {len(folders)}개 중 채점 가능한 제출은 {sum(statuses[s] for s in SCORED):,}건이다.",
    "", "S1·S3은 오류 수정을 명시했고 S2·S4는 초안으로 최종 증명을 작성하도록 지시했다. S3·S4에만 Lean 진단을 붙였다. formal은 형식 증명만, sketch는 같은 입력에 오류가 있는 영어 증명을 덧붙였다.",
    "", "## 셀별 결과", "", "각 값은 통과 / 평가 가능 / 준비된 사례의 설계 분모다. 준비 실패로 유형을 정할 수 없는 문제는 아래에 별도 표시했다.", "", "|모델|조건|제시|구문|이름|타입|누락|전체 142문제|","|---|---|---|---:|---:|---:|---:|---:|"]
    overview=["## 모델별 관측 결과","","각 모델의 계획 분모는 제시 방식당 568셀이다. 마지막 두 열은 같은 모델·사례·조건에서 두 방식 모두 평가한 대응쌍의 변화다.","","|모델|형식 단독 통과/평가|영어 추가 통과/평가|공통 평가|개선|하락|","|---|---:|---:|---:|---:|---:|"]
    for m in MODELS:
        ratios=[]
        paired=Counter()
        for arm in ARMS:
            vals=[v for (k,model,s,a),v in index.items() if model==m and arm==a]
            ratios.append(f"{vals.count('passed')}/{sum(v in SCORED for v in vals)}")
        for k,s in product(folders,CONDITIONS):
            l,r=index.get((k,m,s,"formal")),index.get((k,m,s,"sketch"))
            if l in SCORED and r in SCORED: paired[l=="passed",r=="passed"]+=1
        overview.append("|"+"|".join(map(str,[m,*ratios,sum(paired.values()),paired[False,True],paired[True,False]]))+"|")
    pos=lines.index("## 셀별 결과")
    lines[pos:pos]=overview+[""]
    for m,s,a in product(MODELS,CONDITIONS,ARMS):
        values=[]
        for kind in KINDS+[None]:
            outcomes=[index.get((k,m,s,a)) for k,c in folders.items() if kind is None or c["kind"]==kind]
            values.append(f"{outcomes.count('passed')}/{sum(v in SCORED for v in outcomes)}/{len(outcomes) if kind else 142}")
        lines.append("|"+"|".join([m,s,a,*values])+"|")
    lines+=["","## 대응쌍 비교","","같은 문제·모델의 평가 가능한 두 제출에서 실패→통과를 개선, 통과→실패를 하락으로 셌다. 영어 증명 비교는 네 조건을, 진단 비교는 지시 유형과 제시 방식을 각각 고정했다.","","|모델|오류 유형|변경|공통 평가|개선|하락|둘 다 통과|둘 다 실패|","|---|---|---|---:|---:|---:|---:|---:|"]
    contrasts={"영어 증명 추가":[((s,"formal"),(s,"sketch")) for s in CONDITIONS]}
    for a in ARMS:
        for x,y in [("S1","S3"),("S2","S4")]:
            contrasts[f"진단 추가 {x}→{y} {a}"]=[((x,a),(y,a))]
    for m,t,(label,pairs) in product(MODELS,KINDS,contrasts.items()):
        counts=Counter()
        for k,c in folders.items():
            if c["kind"]!=t: continue
            for x,y in pairs:
                l,r=index.get((k,m,*x)),index.get((k,m,*y))
                if l in SCORED and r in SCORED: counts[l=="passed",r=="passed"]+=1
        lines.append("|"+"|".join(map(str,[m,t,label,sum(counts.values()),counts[False,True],counts[True,False],counts[True,True],counts[False,False]]))+"|")
    alignments={}
    for k,c in folders.items():
        nf=ROOT/"nl"/(k+".json")
        if nf.exists():
            item=load(nf)
            assert item["id"]==c["id"] and item["case_key"]==k
            alignments[k]=item["alignment"]
    lines+=["","## 영어 오류와 형식 오류의 대응","","aligned는 영어의 잘못된 추론이 Lean 결함의 수학적 단계와 대응하는 사례다. semantic_analogue는 구문 오류 등 직접 대응하기 어려운 결함에 같은 증명 단계의 수학적 오류를 넣은 사례다. 네 조건을 합산하여 모델·문제·조건이 같은 두 제시 방식을 비교했다.","","|모델|오류 대응|문제 수|전체 쌍|공통 평가|개선|하락|둘 다 통과|둘 다 실패|","|---|---|---:|---:|---:|---:|---:|---:|---:|"]
    for m,alignment in product([*MODELS,"전체"],["aligned","semantic_analogue"]):
        keys=[k for k,a in alignments.items() if a==alignment]
        counts=Counter()
        model_group=MODELS if m=="전체" else [m]
        for k,s,model in product(keys,CONDITIONS,model_group):
            l,r=index.get((k,model,s,"formal")),index.get((k,model,s,"sketch"))
            if l in SCORED and r in SCORED: counts[l=="passed",r=="passed"]+=1
        lines.append("|"+"|".join(map(str,[m,alignment,len(keys),len(keys)*4*len(model_group),sum(counts.values()),counts[False,True],counts[True,False],counts[True,True],counts[False,False]]))+"|")
    lines+=["","## 상태와 증거","",f"- 허용된 셀 상태별 건수 {dict(sorted(statuses.items()))}",f"- 셀 기록 미생성 {3408-len(index)}건. 판정 대기·인프라 오류는 오답에 포함하지 않았다.",f"- 제외된 버전의 셀 {dict(excluded)}. 제외 규칙은 experiments/week10/full142/exclusions.json에 있다.",f"- 미준비 원본 ID {', '.join(missing_ids) or '없음'}",f"- 미준비 영어 증명 {', '.join(missing_nl) or '없음'}","","### 공개 사례","","각 결과의 같은 폴더에서 prompt.txt와 채점 전 submission.json을 확인할 수 있다.",""]
    for (kind,status),p in sorted(examples.items()):
        if status in SCORED:
            lines.append(f"- {kind}, {status} [{p.parent.relative_to(ROOT/'trials')}]({p.relative_to(ROOT)})")
    lines+=["","### 같은 문제에서 결과가 달라진 예","","한쪽만 통과한 쌍에서 모델, 조건, 제출의 첫 전술과 실제 거절 사유를 확인했다. 각 변경 방향에서 처음 두 사례를 예시로 제시한다.",""]
    selected=Counter()
    for (k,m,cond,arm),left in sorted(index.items()):
        pairs=[]
        if arm=="formal": pairs.append(("영어 증명 추가",cond,"sketch"))
        if cond in {"S1","S2"}: pairs.append(("진단 추가",{"S1":"S3","S2":"S4"}[cond],arm))
        for label,other_cond,other_arm in pairs:
            right=index.get((k,m,other_cond,other_arm))
            if left not in SCORED or right not in SCORED or (left=="passed")==(right=="passed"):continue
            direction="개선" if right=="passed" else "하락"
            if selected[label,direction]>=2:continue
            selected[label,direction]+=1
            pa=Path("trials")/k/m/cond/arm/"result.json"
            pb=Path("trials")/k/m/other_cond/other_arm/"result.json"
            failed=load(ROOT/(pa if right=="passed" else pb))
            reason=" ".join((failed.get("errors") or [failed["status"]])[0].split())[:185]
            passed=load(ROOT/(pb if right=="passed" else pa))
            proof=json.loads(passed["public_output"])["proof"].strip()
            first=" ".join(proof.removeprefix("by").strip().splitlines()[:1])[:100]
            lines.append(f"- **{label} · {direction}** {folders[k]['id']} ({m}, {cond}/{arm} → {other_cond}/{other_arm}). 판정은 {left} → {right}였다. 통과한 증명의 첫 줄은 `{first}`이고 다른 제출의 거절 사유는 «{reason}»였다. [변경 전]({pa}) · [변경 후]({pb})")
    lines+=["","기준선 및 판정 근거는 cases의 단계별 Lean 결과와 grades에 있다. 모델명은 CLI 요청값이다. 사용량 이벤트와 도구 집계는 각 제출 기록에서 확인할 수 있다."]
    stages=Counter()
    aliases = {item['replacement_key']: item['grade_key'] for item in registry.values() if 'grade_key' in item}
    for k in folders:
        folder=ROOT/"cases"/aliases.get(k,k)
        for stage in ("clean","draft","restored"):
            output=folder/(stage+".result.json")
            observation=load(output) if output.exists() else load(folder/"validation.json")["results"][stage]
            stages[stage]+=observation.get("returncode",observation.get("exit_code"))==0
    lines+=["","## 기준선과 모델 실행 계측","",f"검증 자료가 게시된 {len(folders)}문제에서 원본 {stages['clean']}개, 손상 초안 {stages['draft']}개, 복원본 {stages['restored']}개가 Lean을 통과했다. 아래 수치는 허용된 버전의 실행에서 집계했다. 입력 토큰 합계에는 서비스가 별도 표시한 캐시 사용분이 포함될 수 있다.","","|요청 모델|응답 수|사용량 기록|활성 모델명 노출|도구 호출|입력 토큰|출력 토큰|CLI 시간 중앙값(초)|","|---|---:|---:|---:|---:|---:|---:|---:|"]
    for m,rows in telemetry.items():
        times=[r["model_seconds"] for r in rows if "model_seconds" in r]
        vals=[m,sum(bool(r.get("public_output")) for r in rows),sum(r.get("usage") is not None for r in rows),sum(bool(r.get("active_model")) for r in rows),sum(r.get("tool_count",0) for r in rows),sum((r.get("usage") or {}).get("input_tokens",0) for r in rows),sum((r.get("usage") or {}).get("output_tokens",0) for r in rows),round(median(times),1) if times else "—"]
        lines.append("|"+"|".join(map(str,vals))+"|")
    lines+=["","## 판정 해석","","통과에는 고정 선언의 Lean 검증과 허용된 전이 공리 검사를 모두 요구했다. lean_error와 lean_syntax_error는 각각 컴파일 또는 파싱 실패다. proof_policy는 파일럿의 구문 정책에 따른 제외로, 수학적 오류와 구별한다. 파일럿 정책은 이름을 점으로 나눈 각 부분을 금지 목록과 대조하므로 Polynomial.eval 같은 정상 라이브러리 이름도 거절할 수 있다. 준비된 전체 Lean 파일과 바이트 단위로 일치한 제출에는 기존 실제 Lean 결과를 재사용했다.",""]
    for detail,n in policies.most_common(8):
        lines.append(f"- {detail[:180]} ({n}건)")
    reviews=sorted((ROOT/"trials").glob("*/*/*/*/serial-verifier-review.json"))
    if reviews:
        lines+=["","## 검증기 오류 재검사","","최초 오류가 난 제출은 같은 원문으로 가드와 컴파일을 다시 실행했다. 직렬 검사에서도 각 단계에 파일럿과 동일한 180초 한도를 적용했다. 별도 열의 360초 보조 결과는 주 분석의 분모와 판정에서 제외했다.","","|제출|최초 오류|180초 직렬 결과|360초 보조 결과|","|---|---|---|---|"]
        for path in reviews:
            record=load(path)
            first=load(path.with_name("first-grader-error.json"))
            primary=record["result"]
            additional=path.with_name("supplemental-360s.json")
            secondary=load(additional)["result"] if additional.exists() else {}
            def verdict(x):
                return x.get("exception") or x.get("status","—")
            label=str(path.parent.relative_to(ROOT/"trials"))
            lines.append(f"|{label}|[{verdict(first)}]({path.with_name('first-grader-error.json').relative_to(ROOT)})|[{verdict(primary)}]({path.relative_to(ROOT)})|"+(f"[{verdict(secondary)}]({additional.relative_to(ROOT)})" if secondary else "—")+"|")
    aggregate={}
    for m in MODELS:
        aggregate[m]={}
        for label,comparisons in {
            "add_sketch":[((s,"formal"),(s,"sketch")) for s in CONDITIONS],
            "add_diagnostics":[((a,arm),(b,arm)) for a,b in (("S1","S3"),("S2","S4")) for arm in ARMS]
        }.items():
            counts=Counter()
            for k in folders:
                for x,y in comparisons:
                    l,r=index.get((k,m,*x)),index.get((k,m,*y))
                    if l in SCORED and r in SCORED:counts[l=="passed",r=="passed"]+=1
            aggregate[m][label]=dict(planned=568,scored=sum(counts.values()),gains=counts[False,True],losses=counts[True,False],both_pass=counts[True,True],both_fail=counts[False,False])
    summary["paired_by_model"]=aggregate
    save(ROOT/"summary.json",summary)
    introduction=[]
    for factor,label in (("add_sketch","오류가 있는 영어 증명을 추가"),("add_diagnostics","Lean 진단을 추가")):
        total=Counter()
        for m in MODELS:total.update(aggregate[m][factor])
        if total["scored"]:
            pts=100*(total["gains"]-total["losses"])/total["scored"]
            introduction.append(f"세 모델을 합쳐 {label}했을 때 계획한 {total['planned']:,}쌍 중 {total['scored']:,}쌍에서 양쪽 제출을 평가할 수 있었다. 실패→통과 {total['gains']}쌍, 통과→실패 {total['losses']}쌍으로 이 대응쌍 안의 통과율 차이는 {pts:+.2f}%p였다.")
    pos=lines.index("## 모델별 관측 결과")
    lines[pos:pos]=[x for para in introduction for x in (para,"")]
    ix=lines.index("## 셀별 결과")
    diag=["동일한 지시·제시 방식에서 Lean 진단을 추가했을 때의 공통 평가 쌍은 다음과 같다.",""]
    for m in MODELS:
        d=aggregate[m]["add_diagnostics"]
        diag.append(f"- {m}은 {d['scored']}쌍 중 {d['gains']}쌍에서 개선됐고 {d['losses']}쌍에서 하락했다.")
    lines[ix:ix]=diag+[""]
    tmp=ROOT/"report.ko.tmp"
    tmp.write_text("\n".join(lines)+"\n")
    tmp.replace(ROOT/"report.ko.md")
    if "--final" in sys.argv:
        document=(ROOT/"report.ko.md").read_text()
        document=document.replace("](trials/","](../../../metrics/week10/one-shot-142/trials/")
        Path(__file__).with_name("REPORT.ko.md").write_text(document)

if __name__=="__main__":
    main()
