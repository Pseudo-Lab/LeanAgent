# Lean 단회 증명 수정 실험

142문제 × 3모델 × 4조건 × 2제시 방식으로 총 3,408셀을 계획했다. 새 CLI 프로세스는 3,410개이며 품질 검사로 제외한 기록은 2개다. 허용된 사례 142개 중 채점 가능한 제출은 3,406건이다.

S1·S3은 오류 수정을 명시했고 S2·S4는 초안으로 최종 증명을 작성하도록 지시했다. S3·S4에만 Lean 진단을 붙였다. formal은 형식 증명만, sketch는 같은 입력에 오류가 있는 영어 증명을 덧붙였다.

세 모델을 합쳐 오류가 있는 영어 증명을 추가했을 때 계획한 1,704쌍 중 1,702쌍에서 양쪽 제출을 평가할 수 있었다. 실패→통과 136쌍, 통과→실패 116쌍으로 이 대응쌍 안의 통과율 차이는 +1.18%p였다.

세 모델을 합쳐 Lean 진단을 추가했을 때 계획한 1,704쌍 중 1,702쌍에서 양쪽 제출을 평가할 수 있었다. 실패→통과 220쌍, 통과→실패 118쌍으로 이 대응쌍 안의 통과율 차이는 +5.99%p였다.

## 모델별 관측 결과

각 모델의 계획 분모는 제시 방식당 568셀이다. 마지막 두 열은 같은 모델·사례·조건에서 두 방식 모두 평가한 대응쌍의 변화다.

|모델|형식 단독 통과/평가|영어 추가 통과/평가|공통 평가|개선|하락|
|---|---:|---:|---:|---:|---:|
|gpt-6-luna|189/567|206/568|567|93|76|
|gpt-6-sol|441/567|443/568|567|27|25|
|gpt-6-astra|480/568|481/568|568|16|15|

동일한 지시·제시 방식에서 Lean 진단을 추가했을 때의 공통 평가 쌍은 다음과 같다.

- gpt-6-luna은 567쌍 중 107쌍에서 개선됐고 80쌍에서 하락했다.
- gpt-6-sol은 567쌍 중 60쌍에서 개선됐고 22쌍에서 하락했다.
- gpt-6-astra은 568쌍 중 53쌍에서 개선됐고 16쌍에서 하락했다.

## 셀별 결과

각 값은 통과 / 평가 가능 / 준비된 사례의 설계 분모다. 준비 실패로 유형을 정할 수 없는 문제는 아래에 별도 표시했다.

|모델|조건|제시|구문|이름|타입|누락|전체 142문제|
|---|---|---|---:|---:|---:|---:|---:|
|gpt-6-luna|S1|formal|15/36/36|11/35/35|14/35/35|8/36/36|48/142/142|
|gpt-6-luna|S1|sketch|18/36/36|13/35/35|16/35/35|7/36/36|54/142/142|
|gpt-6-luna|S2|formal|15/36/36|7/35/35|11/35/35|11/36/36|44/142/142|
|gpt-6-luna|S2|sketch|16/36/36|8/35/35|10/35/35|4/36/36|38/142/142|
|gpt-6-luna|S3|formal|14/36/36|16/35/35|13/35/35|6/36/36|49/142/142|
|gpt-6-luna|S3|sketch|19/36/36|19/35/35|12/35/35|14/36/36|64/142/142|
|gpt-6-luna|S4|formal|15/36/36|12/34/35|14/35/35|7/36/36|48/141/142|
|gpt-6-luna|S4|sketch|11/36/36|17/35/35|11/35/35|11/36/36|50/142/142|
|gpt-6-sol|S1|formal|31/36/36|29/35/35|27/35/35|25/36/36|112/142/142|
|gpt-6-sol|S1|sketch|29/36/36|30/35/35|27/35/35|22/36/36|108/142/142|
|gpt-6-sol|S2|formal|30/36/36|24/35/35|25/35/35|22/36/36|101/142/142|
|gpt-6-sol|S2|sketch|32/36/36|25/35/35|23/35/35|22/36/36|102/142/142|
|gpt-6-sol|S3|formal|30/36/36|28/35/35|29/35/35|27/36/36|114/142/142|
|gpt-6-sol|S3|sketch|28/36/36|31/35/35|31/35/35|27/36/36|117/142/142|
|gpt-6-sol|S4|formal|31/36/36|29/34/35|27/35/35|27/36/36|114/141/142|
|gpt-6-sol|S4|sketch|31/36/36|30/35/35|30/35/35|25/36/36|116/142/142|
|gpt-6-astra|S1|formal|34/36/36|31/35/35|29/35/35|24/36/36|118/142/142|
|gpt-6-astra|S1|sketch|33/36/36|32/35/35|29/35/35|24/36/36|118/142/142|
|gpt-6-astra|S2|formal|31/36/36|30/35/35|27/35/35|24/36/36|112/142/142|
|gpt-6-astra|S2|sketch|32/36/36|29/35/35|31/35/35|22/36/36|114/142/142|
|gpt-6-astra|S3|formal|33/36/36|32/35/35|29/35/35|29/36/36|123/142/142|
|gpt-6-astra|S3|sketch|34/36/36|33/35/35|30/35/35|29/36/36|126/142/142|
|gpt-6-astra|S4|formal|33/36/36|33/35/35|31/35/35|30/36/36|127/142/142|
|gpt-6-astra|S4|sketch|34/36/36|33/35/35|29/35/35|27/36/36|123/142/142|

## 대응쌍 비교

같은 문제·모델의 평가 가능한 두 제출에서 실패→통과를 개선, 통과→실패를 하락으로 셌다. 영어 증명 비교는 네 조건을, 진단 비교는 지시 유형과 제시 방식을 각각 고정했다.

|모델|오류 유형|변경|공통 평가|개선|하락|둘 다 통과|둘 다 실패|
|---|---|---|---:|---:|---:|---:|---:|
|gpt-6-luna|syntax|영어 증명 추가|144|28|23|36|57|
|gpt-6-luna|syntax|진단 추가 S1→S3 formal|36|8|9|6|13|
|gpt-6-luna|syntax|진단 추가 S2→S4 formal|36|6|6|9|15|
|gpt-6-luna|syntax|진단 추가 S1→S3 sketch|36|7|6|12|11|
|gpt-6-luna|syntax|진단 추가 S2→S4 sketch|36|4|9|7|16|
|gpt-6-luna|name|영어 증명 추가|139|27|16|30|66|
|gpt-6-luna|name|진단 추가 S1→S3 formal|35|10|5|6|14|
|gpt-6-luna|name|진단 추가 S2→S4 formal|34|9|4|3|18|
|gpt-6-luna|name|진단 추가 S1→S3 sketch|35|10|4|9|12|
|gpt-6-luna|name|진단 추가 S2→S4 sketch|35|10|1|7|17|
|gpt-6-luna|type|영어 증명 추가|140|14|17|35|74|
|gpt-6-luna|type|진단 추가 S1→S3 formal|35|3|4|10|18|
|gpt-6-luna|type|진단 추가 S2→S4 formal|35|7|4|7|17|
|gpt-6-luna|type|진단 추가 S1→S3 sketch|35|3|7|9|16|
|gpt-6-luna|type|진단 추가 S2→S4 sketch|35|5|4|6|20|
|gpt-6-luna|omission|영어 증명 추가|144|24|20|12|88|
|gpt-6-luna|omission|진단 추가 S1→S3 formal|36|3|5|3|25|
|gpt-6-luna|omission|진단 추가 S2→S4 formal|36|2|6|5|23|
|gpt-6-luna|omission|진단 추가 S1→S3 sketch|36|11|4|3|18|
|gpt-6-luna|omission|진단 추가 S2→S4 sketch|36|9|2|2|23|
|gpt-6-sol|syntax|영어 증명 추가|144|3|5|117|19|
|gpt-6-sol|syntax|진단 추가 S1→S3 formal|36|1|2|29|4|
|gpt-6-sol|syntax|진단 추가 S2→S4 formal|36|2|1|29|4|
|gpt-6-sol|syntax|진단 추가 S1→S3 sketch|36|1|2|27|6|
|gpt-6-sol|syntax|진단 추가 S2→S4 sketch|36|1|2|30|3|
|gpt-6-sol|name|영어 증명 추가|139|11|5|105|18|
|gpt-6-sol|name|진단 추가 S1→S3 formal|35|2|3|26|4|
|gpt-6-sol|name|진단 추가 S2→S4 formal|34|7|2|22|3|
|gpt-6-sol|name|진단 추가 S1→S3 sketch|35|3|2|28|2|
|gpt-6-sol|name|진단 추가 S2→S4 sketch|35|7|2|23|3|
|gpt-6-sol|type|영어 증명 추가|140|7|4|104|25|
|gpt-6-sol|type|진단 추가 S1→S3 formal|35|3|1|26|5|
|gpt-6-sol|type|진단 추가 S2→S4 formal|35|4|2|23|6|
|gpt-6-sol|type|진단 추가 S1→S3 sketch|35|4|0|27|4|
|gpt-6-sol|type|진단 추가 S2→S4 sketch|35|7|0|23|5|
|gpt-6-sol|omission|영어 증명 추가|144|6|11|90|37|
|gpt-6-sol|omission|진단 추가 S1→S3 formal|36|3|1|24|8|
|gpt-6-sol|omission|진단 추가 S2→S4 formal|36|5|0|22|9|
|gpt-6-sol|omission|진단 추가 S1→S3 sketch|36|5|0|22|9|
|gpt-6-sol|omission|진단 추가 S2→S4 sketch|36|5|2|20|9|
|gpt-6-astra|syntax|영어 증명 추가|144|5|3|128|8|
|gpt-6-astra|syntax|진단 추가 S1→S3 formal|36|1|2|32|1|
|gpt-6-astra|syntax|진단 추가 S2→S4 formal|36|3|1|30|2|
|gpt-6-astra|syntax|진단 추가 S1→S3 sketch|36|1|0|33|2|
|gpt-6-astra|syntax|진단 추가 S2→S4 sketch|36|2|0|32|2|
|gpt-6-astra|name|영어 증명 추가|140|2|1|125|12|
|gpt-6-astra|name|진단 추가 S1→S3 formal|35|2|1|30|2|
|gpt-6-astra|name|진단 추가 S2→S4 formal|35|4|1|29|1|
|gpt-6-astra|name|진단 추가 S1→S3 sketch|35|2|1|31|1|
|gpt-6-astra|name|진단 추가 S2→S4 sketch|35|5|1|28|1|
|gpt-6-astra|type|영어 증명 추가|140|5|2|114|19|
|gpt-6-astra|type|진단 추가 S1→S3 formal|35|1|1|28|5|
|gpt-6-astra|type|진단 추가 S2→S4 formal|35|4|0|27|4|
|gpt-6-astra|type|진단 추가 S1→S3 sketch|35|2|1|28|4|
|gpt-6-astra|type|진단 추가 S2→S4 sketch|35|1|3|28|3|
|gpt-6-astra|omission|영어 증명 추가|144|4|9|98|33|
|gpt-6-astra|omission|진단 추가 S1→S3 formal|36|6|1|23|6|
|gpt-6-astra|omission|진단 추가 S2→S4 formal|36|8|2|22|4|
|gpt-6-astra|omission|진단 추가 S1→S3 sketch|36|6|1|23|6|
|gpt-6-astra|omission|진단 추가 S2→S4 sketch|36|5|0|22|9|

## 영어 오류와 형식 오류의 대응

aligned는 영어의 잘못된 추론이 Lean 결함의 수학적 단계와 대응하는 사례다. semantic_analogue는 구문 오류 등 직접 대응하기 어려운 결함에 같은 증명 단계의 수학적 오류를 넣은 사례다. 네 조건을 합산하여 모델·문제·조건이 같은 두 제시 방식을 비교했다.

|모델|오류 대응|문제 수|전체 쌍|공통 평가|개선|하락|둘 다 통과|둘 다 실패|
|---|---|---:|---:|---:|---:|---:|---:|---:|
|gpt-6-luna|aligned|38|152|152|26|21|17|88|
|gpt-6-luna|semantic_analogue|104|416|415|67|55|96|197|
|gpt-6-sol|aligned|38|152|152|6|11|98|37|
|gpt-6-sol|semantic_analogue|104|416|415|21|14|318|62|
|gpt-6-astra|aligned|38|152|152|4|9|106|33|
|gpt-6-astra|semantic_analogue|104|416|416|12|6|359|39|
|전체|aligned|38|456|456|36|41|221|158|
|전체|semantic_analogue|104|1248|1246|100|75|773|298|

## 상태와 증거

- 허용된 셀 상태별 건수 {'grader_error': 2, 'lean_error': 630, 'lean_syntax_error': 69, 'passed': 2240, 'proof_policy': 467}
- 셀 기록 미생성 0건. 판정 대기·인프라 오류는 오답에 포함하지 않았다.
- 제외된 버전의 셀 {'submitted': 2}. 제외 규칙은 experiments/week10/full142/exclusions.json에 있다.
- 미준비 원본 ID 없음
- 미준비 영어 증명 없음

### 공개 사례

사례 키·모델·지시·제시 방식은 [문항별 판정과 입력·응답 해시](../results/one-shot-142.jsonl)에서 찾을 수 있다.

- name, lean_error mini-amc12a-2008-p2/gpt-6-luna/S4/formal
- name, lean_syntax_error final-f027/gpt-6-sol/S2/sketch
- name, passed mini-mathd-algebra-109/gpt-6-sol/S2/formal
- name, proof_policy mini-mathd-algebra-109/gpt-6-luna/S2/formal
- omission, lean_error mini-mathd-algebra-15/gpt-6-sol/S2/formal
- omission, lean_syntax_error final-f020/gpt-6-luna/S2/formal
- omission, passed mini-mathd-algebra-15/gpt-6-astra/S3/formal
- omission, proof_policy mini-mathd-algebra-15/gpt-6-luna/S2/formal
- syntax, lean_error final-f042/gpt-6-luna/S2/formal
- syntax, lean_syntax_error final-f018/gpt-6-luna/S4/sketch
- syntax, passed mini-algebra-manipexpr-2erprsqpesqeqnrpnesq/gpt-6-sol/S2/formal
- syntax, proof_policy mini-algebra-manipexpr-2erprsqpesqeqnrpnesq/gpt-6-luna/S4/formal
- type, lean_error mini-numbertheory-2dvd4expn/gpt-6-luna/S2/sketch
- type, lean_syntax_error final-f017/gpt-6-luna/S2/sketch
- type, passed mini-numbertheory-2dvd4expn/gpt-6-sol/S2/formal
- type, proof_policy mini-numbertheory-2dvd4expn/gpt-6-luna/S2/formal

### 같은 문제에서 결과가 달라진 예

한쪽만 통과한 쌍에서 모델, 조건, 제출의 첫 전술과 실제 거절 사유를 확인했다. 각 변경 방향에서 처음 두 사례를 예시로 제시한다.

- **진단 추가 · 개선** arena/F001 (gpt-6-astra, S1/formal → S3/formal). 판정은 lean_error → passed였다. 통과한 증명의 첫 줄은 `intros Hup Hinit`이고 다른 제출의 거절 사유는 «Unknown identifier `InitStateLength`»였다. 변경 전 · 변경 후
- **진단 추가 · 개선** arena/F001 (gpt-6-astra, S1/sketch → S3/sketch). 판정은 lean_error → passed였다. 통과한 증명의 첫 줄은 `intros Hup Hinit`이고 다른 제출의 거절 사유는 «Unknown identifier `InitStateLength`»였다. 변경 전 · 변경 후
- **영어 증명 추가 · 개선** arena/F002 (gpt-6-luna, S1/formal → S1/sketch). 판정은 lean_error → passed였다. 통과한 증명의 첫 줄은 `induction e generalizing Δ₁ τ with`이고 다른 제출의 거절 사유는 «unsolved goals T : LExprParams tcInterp : TyConstrInterp opInterp : OpInterp tcInterp fvarVal : FreeVarVal T tcInterp vt : TyVarVal e : LExpr T.mono τ : LMonoTy Δ₁ Δ₂ Δ₂' : List LMonoTy»였다. 변경 전 · 변경 후
- **진단 추가 · 하락** arena/F002 (gpt-6-luna, S1/sketch → S3/sketch). 판정은 passed → lean_error였다. 통과한 증명의 첫 줄은 `induction e generalizing Δ₁ τ with`이고 다른 제출의 거절 사유는 «Type mismatch: After simplification, term ih_body has type @Eq (TyDenote tcInterp vt LMonoTy.bool) (LExpr.denote tcInterp opInterp fvarVal vt (HList.cons x (HList.append bv₁ bv₂)) body »였다. 변경 전 · 변경 후
- **영어 증명 추가 · 하락** arena/F002 (gpt-6-sol, S3/formal → S3/sketch). 판정은 passed → lean_error였다. 통과한 증명의 첫 줄은 `induction e generalizing Δ₁ τ with`이고 다른 제출의 거절 사유는 «Type mismatch: After simplification, term ih_body has type @Eq (TyDenote tcInterp vt LMonoTy.bool) (LExpr.denote tcInterp opInterp fvarVal vt (HList.cons x (HList.append bv₁ bv₂)) body »였다. 변경 전 · 변경 후
- **진단 추가 · 하락** arena/F003 (gpt-6-luna, S2/sketch → S4/sketch). 판정은 passed → lean_error였다. 통과한 증명의 첫 줄은 `match e with`이고 다른 제출의 거절 사유는 «Function expected at LExpr.HasTypeA_to_typeCheck h but this term has type LExpr.typeCheck Δ (LExpr.op m o none) = some τ Note: Expected a function because this term is being applied to »였다. 변경 전 · 변경 후
- **영어 증명 추가 · 하락** arena/F003 (gpt-6-luna, S4/formal → S4/sketch). 판정은 passed → lean_error였다. 통과한 증명의 첫 줄은 `match e with`이고 다른 제출의 거절 사유는 «Function expected at LExpr.HasTypeA_to_typeCheck h but this term has type LExpr.typeCheck Δ (LExpr.op m o none) = some τ Note: Expected a function because this term is being applied to »였다. 변경 전 · 변경 후
- **영어 증명 추가 · 개선** arena/F004 (gpt-6-luna, S1/formal → S1/sketch). 판정은 lean_syntax_error → passed였다. 통과한 증명의 첫 줄은 `have ⟨h_op, h_args⟩ := getLFuncCall_eraseMetadata_congr e₁ e₂ h_eM`이고 다른 제출의 거절 사유는 «repair guard: <repair_body>:24:14: expected end of input»였다. 변경 전 · 변경 후

기준선 및 판정 근거는 cases의 단계별 Lean 결과와 grades에 있다. 모델명은 CLI 요청값이다. 사용량 이벤트와 도구 집계는 각 제출 기록에서 확인할 수 있다. F018의 모델 입력은 기존 키로 유지하고 감사 대상 이름을 고친 v2로 판정했다.

## 기준선과 모델 실행 계측

검증 자료가 게시된 142문제에서 원본 142개, 손상 초안 0개, 복원본 142개가 Lean을 통과했다. 아래 수치는 허용된 버전의 실행에서 집계했다. 입력 토큰 합계에는 서비스가 별도 표시한 캐시 사용분이 포함될 수 있다.

|요청 모델|응답 수|사용량 기록|활성 모델명 노출|도구 호출|입력 토큰|출력 토큰|CLI 시간 중앙값(초)|
|---|---:|---:|---:|---:|---:|---:|---:|
|gpt-6-luna|1136|1136|0|0|12850141|909513|18.4|
|gpt-6-sol|1136|1136|0|0|13029754|1642132|11.8|
|gpt-6-astra|1136|1136|0|0|13538606|1047496|9.4|

## 판정 해석

통과에는 고정 선언의 Lean 검증과 허용된 전이 공리 검사를 모두 요구했다. lean_error와 lean_syntax_error는 각각 컴파일 또는 파싱 실패다. proof_policy는 파일럿의 구문 정책에 따른 제외로, 수학적 오류와 구별한다. 파일럿 정책은 이름을 점으로 나눈 각 부분을 금지 목록과 대조하므로 Polynomial.eval 같은 정상 라이브러리 이름도 거절할 수 있다. 준비된 전체 Lean 파일과 바이트 단위로 일치한 제출에는 기존 실제 Lean 결과를 재사용했다.

- by 형식 또는 길이 제한 (335건)
- repair guard: forbidden syntax or identifier `eval` (33건)
- repair guard: forbidden syntax or identifier `native_decide` (20건)
- repair guard: forbidden syntax or identifier `Polynomial.eval` (18건)
- repair guard: forbidden syntax or identifier `#[` (18건)
- repair guard: forbidden syntax or identifier `unsafe` (14건)
- repair guard: forbidden syntax or identifier `sorry` (9건)
- repair guard: forbidden syntax or identifier `#` (9건)

## 검증기 오류 재검사

최초 오류가 난 제출은 같은 원문으로 가드와 컴파일을 다시 실행했다. 직렬 검사에서도 각 단계에 파일럿과 동일한 180초 한도를 적용했다. 별도 열의 360초 보조 결과는 주 분석의 분모와 판정에서 제외했다.

|제출|최초 오류|180초 직렬 결과|360초 보조 결과|
|---|---|---|---|
|final-f019/gpt-6-luna/S4/formal|TimeoutExpired|TimeoutExpired|TimeoutExpired|
|final-f019/gpt-6-sol/S4/formal|TimeoutExpired|TimeoutExpired|TimeoutExpired|
|final-f060/gpt-6-astra/S3/formal|TimeoutExpired|passed|—|
|final-f060/gpt-6-astra/S4/formal|TimeoutExpired|passed|—|
|final-f060/gpt-6-sol/S4/sketch|TimeoutExpired|passed|—|
