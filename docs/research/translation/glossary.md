# Mathematics in Lean 번역 용어집

교재를 번역할 때 영문 용어를 찾아 대한수학회 한글명과 원문 문맥을 확인한다. 팀에서 함께 쓰기로 한 표현은 ‘팀 공통 표기’ 칸에 적는다. 빈칸은 아직 공통 표기를 정하지 않은 항목이다. 핵심 용어는 절에서 처음 나올 때 ‘한국어(영어)’로 쓴다.

교재 13개 장의 도입부와 43개 절의 영어 본문을 대한수학회 수학용어 목록 10,150개 항목과 대조했다. 대소문자를 구분하지 않고 복수형도 검색했다. Lean 코드와 색인은 집계에서 제외했다. 원문 위치에서 정수는 장 도입부, 점으로 이어진 번호는 절을 뜻한다.

- 영어 원문은 Jeremy Avigad와 Patrick Massot의 *Mathematics in Lean*이다. [대조에 사용한 교재 판본](https://github.com/Pseudo-Lab/mathematics_in_lean_source_ko/tree/24266ae3f332bb3c8cbfd548f5c3732c54ca8c20)
- 대한수학회 한글명에는 조회된 표기를 모두 실었다. 영문명에 걸린 링크에서 출처를 확인할 수 있다. [대한수학회 수학용어 전체 목록](https://www.kms.or.kr/mathdict/list.html)
- Lean 용어는 언어 참조 문서에서도 확인할 수 있다. [타입 체계](https://lean-lang.org/doc/reference/latest/The-Type-System/) · [전술 증명](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/)

교재 원문과 프로젝트가 작성한 번역 표기 및 설명의 라이선스는 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)이다.

## 용어 대조표

| 영문명 | 대한수학회 한글명 | 원문 위치 | 팀 공통 표기 |
| --- | --- | --- | --- |
| [a priori](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=0) | 사전, 선험적 | 8.2, 10.1, 10.4 |  |
| [Abelian group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=0) | 아벨 군, 가환군 | 2.2, 7.2, 8.1, 10.4 |  |
| [absolute](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=0) | 절대 | 2.4, 3.1, 3.5, 3.6 |  |
| [absolute value](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=60) | 절대값 | 2.4, 3.1, 3.5, 3.6 |  |
| [absorption](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=90) | 흡수법칙 | 2.5 |  |
| [absorption law](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=90) | 흡수법칙 | 2.5 |  |
| [abstract algebra](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=90) | 추상대수학 | 9.1 |  |
| [action](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=120) | 작용 | 9.1, 10.1 |  |
| [action of a group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=120) | 군의 작용 | 9.1 |  |
| [addition](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=150) | 덧셈, 가법, 더하기 | 2.1, 2.2, 2.3, 2.4, 3.6, 5.2, 7.1, 7.2, 7.3, 8.1, 9.1, 9.2, 10.1, 10.2, 11.2, 11.3 |  |
| [additive](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=150) | 가법적인, 덧셈의 | 2.2, 7.2, 8, 8.1, 9.1, 9.2, 10.1, 12.2, 13.2 |  |
| [additive group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=150) | 덧셈군, 가법군 | 2.2, 7.2, 8, 8.1, 9.1, 10.1 |  |
| [additive inverse](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=150) | 덧셈역원, 가법역원, 덧셈에 관한 역원 | 2.2 |  |
| [adjacency matrix](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=150) | 인접행렬 | 10.4 |  |
| [affine](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=180) | 아핀 | 9.1 |  |
| [affine space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=210) | 아핀공간 | 9.1 |  |
| [algebra](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=240) | 집합대수, 대수 | 2.2, 8.2, 9.1, 9.2, 10, 10.1, 10.2, 10.3, 10.4, 11.2, 12.2, 13.2, 13.3 |  |
| [algebra of sets](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=240) | 집합대수 | 13.2 |  |
| [algebraic](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=240) | 대수적인 | 2.1, 2.2, 2.5, 3.1, 5.1, 6.1, 7, 7.1, 7.2, 7.3, 8, 8.1, 8.2, 8.3, 9, 9.1, 9.2, 10.1, 10.2, 10.4, 11.1 |  |
| [algebraic geometry](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=240) | 대수기하(학) | 9.2 |  |
| [algebraic structure](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=270) | 대수구조 | 2.1, 2.2, 2.5, 3.1, 5.1, 6.1, 7, 7.2, 8.1, 8.2, 8.3, 9, 9.1, 9.2, 10.1, 10.4 |  |
| [algorithm](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=270) | 셈법, 알고리즘 | 6.1, 7.3 |  |
| [almost all](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=270) | 거의 모든 | 10.4 |  |
| [almost everywhere](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=300) | 거의 어디서나 | 11.1, 13.2 |  |
| [analysis](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=330) | 해석(학), 분석 | 1.1, 7.2, 10.1, 12 |  |
| [analytic](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=330) | 해석(적) | 12.2 |  |
| [analytic function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=360) | 해석함수 | 12.2 |  |
| [angle](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=360) | 각(도) | 3.2, 3.4 |  |
| [arbitrary](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=480) | 임의의 | 2.2, 2.4, 2.5, 3.2, 3.5, 4.2, 4.3, 5.1, 5.2, 5.3, 5.4, 7.1, 7.2, 7.3, 9.1, 10.1, 10.2, 10.4 |  |
| [argument](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=540) | 편각, 논증 | 2.1, 2.2, 2.3, 2.4, 2.5, 3.1, 3.2, 3.6, 4, 4.2, 4.3, 5.1, 5.2, 5.3, 5.4, 6.2, 7.2, 7.3, 8.1, 8.2, 8.3, 9.1, 9.2, 10.1, 10.2, 10.4, 11.1, 11.2 |  |
| [arithmetic](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=540) | 산술, 셈법 | 2.3, 2.5, 5.4, 6.2 |  |
| [arithmetic operation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=540) | 산술연산 | 5.4 |  |
| [array](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=540) | 배열 | 10.4 |  |
| [associativity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=570) | 결합성 | 2.1, 2.4, 2.5, 5.2, 8.1, 9.2 |  |
| [assumption](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=570) | 가정, 가설 | 1.2, 2.1, 3.1, 3.2, 3.4, 3.5, 3.6, 4.1, 4.2, 5.1, 5.2, 5.3, 9.1, 9.2, 10.4, 11.1, 11.2, 11.3, 12.1, 12.2, 13.2, 13.3 |  |
| [asymmetry](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=570) | 비대칭성 | 3.3 |  |
| [asymptotic](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=570) | 점근적 | 12.2 |  |
| [average](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=660) | 평균, 평균값 | 7.1 |  |
| [axiom](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=690) | 공리 | 2.1, 2.2, 2.5, 3.1, 4.2, 7.2, 7.3, 8.1, 9.2, 10.1, 10.2, 11.3, 13.2 |  |
| [axiom of choice](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=690) | 선택공리, 선출공리 | 4.2, 11.3 |  |
| [axiomatic set theory](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=690) | 공리적 집합론 | 4 |  |
| [ball](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=750) | 공 | 11.2 |  |
| [Banach space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=750) | 바나흐 공간 | 12.2, 13.2, 13.3 |  |
| [Banach-Steinhaus theorem](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=750) | 바나흐-스타인하우스(의) 정리 | 12.2 |  |
| [base](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=780) | 기저, 밑, 바탕 | 5.2, 5.3, 5.4, 6.3, 8.2, 9.2, 10.4, 11.1, 11.2, 12.2 |  |
| [basis](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=780) | 기저, 밑, 바탕 | 7.2, 10.4, 11.1, 11.2, 11.3 |  |
| [bijection](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=900) | 일대일 대응함수, 전단사함수 | 4.3, 7.2, 9.1, 10.4 |  |
| [bijective](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=900) | 전단사(의), 일대일 대응(의) | 4.3, 7.2, 9.1, 10.1 |  |
| [bilinear](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=900) | 이중선형의, 쌍선형의 | 13.3 |  |
| [bilinear form](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=900) | 이중선형형식, 쌍선형형식 | 13.3 |  |
| [binary](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=900) | 이항의 | 2.3, 2.5, 3.4, 5.2, 6.1, 6.3, 7.2, 8.1, 10.3 |  |
| [binary operation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=930) | 이항연산 | 2.3, 6.1, 7.2, 8.1 |  |
| [binary relation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=930) | 이항관계 | 2.5, 3.4, 7.2 |  |
| [bipartite graph](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=960) | 이분그래프 | 6.2, 7.2 |  |
| [block](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=990) | 블록, 구획 | 2.1, 2.2, 2.3, 2.4, 5.3, 9.1 |  |
| [Bochner integral](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=990) | 보크너(의) 적분 | 13.2 |  |
| [both sides](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1050) | 양변 | 2.2, 4.3, 5.1, 5.2, 8.1 |  |
| [bottom](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1050) | 최저원(소) | 6.1, 6.3, 8.1, 9.1, 9.2, 10.2, 11.1 |  |
| [bottom element](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1050) | 최저원소 | 6.1, 9.1, 9.2, 10.2, 11.1 |  |
| [bound](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1050) | 경계 | 2.5, 3.1, 3.2, 3.3, 3.6, 4.1, 5.2, 7.3, 11.2 |  |
| [bounded](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1050) | 유계 | 3.2, 3.6, 4.1, 5.3, 6.1, 10.2, 11.2, 12.2 |  |
| [box](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1080) | 직육면체 | 5.1 |  |
| [bracket](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1080) | (대)괄호(연산), 큰 묶음표 | 2.1, 2.2, 3.1, 3.2, 3.4, 7, 8.1, 9.1 |  |
| [branch](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1110) | 분지, 가지 | 3.5, 4, 6.3, 8 |  |
| [bundle](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1140) | 속, 다발 | 7.1, 7.2, 8.2, 9.2 |  |
| [calculation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1140) | 계산, 셈법, 셈 | 1.2, 2.1, 2.3, 3.5, 5.2, 6.2, 7.3 |  |
| [calculus](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1140) | 미적분학, 미분적분학 | 11, 11.2, 12, 12.1, 12.2, 13.1 |  |
| [canonical](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1140) | 기본적 | 3.2, 3.5, 4.1, 5.2, 7.2, 10.4 |  |
| [canonical basis](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1140) | 표준기저 | 10.4 |  |
| [cardinal](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1200) | 기수 | 10.4 |  |
| [cardinality](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1200) | 기수, 집합의 크기 | 4.3, 6.1, 6.2, 9.1 |  |
| [carrier](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1200) | 운반자 | 2.5, 7.2, 8.3, 10.2 |  |
| [Cartesian product](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1200) | 데카르트 곱 | 6.1 |  |
| [category](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1230) | 카테고리, 범주 | 7.2, 11.3, 12.2 |  |
| [Cauchy sequence](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1230) | 코시 열, 코시 수열 | 11.2 |  |
| [center](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1260) | 중심 | 1.2, 4.3, 11.2 |  |
| [characteristic](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1350) | 지표, 표수 | 10.4 |  |
| [circle](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1380) | 원 | 9.2 |  |
| [class](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1440) | 류, 계급 | 2.5, 5.1, 6.1, 7.2, 7.3, 8, 8.1, 8.2, 8.3, 9.1, 9.2, 10.1, 10.2, 10.4, 11.1, 11.2, 12, 13.2 |  |
| [classical logic](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1440) | 고전논리 | 4.1, 4.2, 4.3, 5.3 |  |
| [closed](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1470) | 닫힌 | 2.2, 6.1, 11.1, 11.2, 11.3 |  |
| [closed ball](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1470) | 닫힌 공 | 11.2 |  |
| [closed set](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1500) | 닫힌 집합, 폐집합 | 11.2, 11.3 |  |
| [closure](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1500) | 폐포 | 9.1, 10.2, 11.1, 11.2, 11.3 |  |
| [cluster point](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1500) | 집적점 | 11.3 |  |
| [codomain](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1530) | 공(변)역 | 3.1, 3.2, 3.6, 5.2, 5.3, 11 |  |
| [coefficient](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1530) | 계수 | 7.2, 9.2, 10.3, 10.4 |  |
| [collection](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1560) | 모임, 집합 | 2.2, 2.5, 3.1, 4.1, 7.1, 7.2, 10.4, 11.1, 11.3, 13.2 |  |
| [column](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1560) | 열 | 10.4 |  |
| [column vector](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1560) | 열벡터 | 10.4 |  |
| [combinatorics](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1590) | 조합론, 조합수학 | 6.2 |  |
| [common divisor](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1590) | 공약수 | 2.4, 7.3 |  |
| [common multiple](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1590) | 공배수 | 2.4 |  |
| [commutative](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1590) | 가환적인, 교환가능한 | 2.1, 2.2, 2.4, 2.5, 3.2, 3.5, 4.1, 5.1, 5.2, 6.1, 7.2, 7.3, 8, 8.1, 8.3, 9.1, 9.2, 10.1, 10.4, 12.2 |  |
| [commutative algebra](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1590) | 가환대수 | 9.2 |  |
| [commutative group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1620) | 가환군, 교환군 | 10.1, 12.2 |  |
| [commutative ring](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1620) | 교환환, 가환환 | 2.1, 2.2, 2.5, 3.2, 3.5, 7.2, 7.3, 8, 9.2, 10.1 |  |
| [commutativity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1620) | 교환성, 가환성 | 2.2, 2.5, 3.5, 5.2, 9.2 |  |
| [commute](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1620) | 교환 | 9.2 |  |
| [compact](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1620) | 콤팩트, 옹골찬 | 11.2, 11.3, 13.3 |  |
| [compact metric space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1620) | 콤팩트거리공간 | 11.2 |  |
| [compact set](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1650) | 콤팩트집합, 옹골찬 집합 | 11.2, 11.3, 13.3 |  |
| [compact space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1650) | 콤팩트공간, 옹골찬 공간 | 11.2 |  |
| [compactness](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1650) | 콤팩트성 | 11.2, 11.3 |  |
| [complement](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1650) | 여집합, 여공간 | 4.3, 11.1, 11.2, 11.3, 13.2 |  |
| [complete](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1680) | 완비, 완전 | 1.2, 2.2, 3.1, 3.3, 5.2, 5.3, 6.2, 8.2, 8.3, 9.1, 9.2, 10.2, 11.1, 11.2, 11.3, 12.2 |  |
| [complete lattice](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1680) | 완비격자 | 8.3, 9.1, 9.2, 10.2, 11.1, 11.3 |  |
| [complete metric space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1710) | 완비거리공간 | 11.2 |  |
| [complete normed space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1710) | 완비노름공간 | 12.2 |  |
| [complete space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1710) | 완비공간 | 11.2 |  |
| [completeness](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1740) | 완비성, 완전성 | 11.2 |  |
| [completion](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1740) | 완비(화) | 2.3, 3.1, 4.1, 5.1 |  |
| [complex](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1740) | 복합체, 복소 | 1.2, 2.2, 3, 3.2, 5.1, 7.3, 10.1, 12.1, 13.3 |  |
| [complex analysis](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1740) | 복소해석학 | 10.1 |  |
| [complex number](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1770) | 복소수 | 2.2, 5.1, 7.3 |  |
| [component](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1800) | 성분 | 3.2, 3.4, 4.3, 7.1, 7.2, 7.3, 10.4, 11.2, 13.2 |  |
| [compose](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1800) | 합성하다 | 9.1, 11, 11.1, 11.2 |  |
| [composition](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1800) | 합성, 결합 | 3.1, 3.2, 4.3, 7.2, 8.2, 9.1, 9.2, 10.1, 11.1, 11.2, 11.3 |  |
| [computation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1830) | 계산, 셈 | 5.4, 9.1 |  |
| [conclusion](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1830) | 결론 | 2.2, 2.3, 2.4, 3.1, 3.5, 3.6, 5.1 |  |
| [congruent](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1920) | 합동(인) | 5.3 |  |
| [conjugate](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1920) | 켤레, 공액 | 5.4, 7.3, 9.1 |  |
| [conjugate function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1950) | 켤레함수, 공액함수 | 7.3 |  |
| [conjugation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1950) | 켤레화 | 9.1 |  |
| [conjunction](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1950) | 논리곱 | 2.3, 3.2, 3.3, 3.4, 3.5, 8.2 |  |
| [connective](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1980) | 접속어 | 2.3, 2.5, 6.3 |  |
| [consecutive](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=1980) | 계속되는 | 5.4, 6.2 |  |
| [constant](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2010) | 상수 | 2.2, 3.1, 3.6, 6.3, 9.2, 13.3 |  |
| [constant function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2010) | 상수함수 | 13.3 |  |
| [context](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2010) | 문맥 | 2.1, 2.2, 2.3, 3.2, 3.3, 3.4, 5.1, 5.4, 7.3, 8.1, 9.1, 9.2, 10.1, 10.2, 10.4, 11.2, 11.3, 12.1, 12.2, 13.2 |  |
| [continuity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2040) | 연속성, 연속 | 7.2, 8.2, 11, 11.2, 11.3 |  |
| [continuous](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2040) | 연속(적)인, 연속(의) | 8.2, 10.1, 11.2, 11.3, 12.2, 13.3 |  |
| [continuous extension](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2040) | 연속적 확장 | 11.3 |  |
| [continuous function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2040) | 연속함수 | 8.2, 11.2, 11.3 |  |
| [continuous mapping](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2040) | 연속사상 | 11.3 |  |
| [continuously differentiable](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2070) | 연속미분가능, 연속적으로 미분할 수 있는 | 12.2 |  |
| [continuum](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2070) | 연속체 | 3.1 |  |
| [continuum hypothesis](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2070) | 연속체 가설 | 3.1 |  |
| [contraction](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2070) | 축약 | 3.1 |  |
| [contradiction](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2070) | 모순 | 3.3, 4.3, 5.1, 5.3 |  |
| [contravariant](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2100) | 반변 | 11.1, 11.3 |  |
| [converge](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2100) | 수렴한다 | 3.6, 11, 11.1, 11.2 |  |
| [convergence](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2130) | 수렴(성) | 3.6, 8.1, 11, 11.1, 11.2, 11.3, 13.3 |  |
| [convergence theorem](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2130) | 수렴정리 | 13.3 |  |
| [convergent](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2130) | 수렴하는 | 3.6, 11.2 |  |
| [converse](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2160) | 역 | 3.3, 5.3, 9.1, 11.2 |  |
| [convolution](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2190) | 합성곱, 포갬 | 13.1, 13.3 |  |
| [coordinate](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2190) | 좌표 | 6.2, 9.2, 10.4 |  |
| [coordinate plane](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2190) | 좌표평면 | 6.2 |  |
| [coprime](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2190) | 서로소 | 5.1, 5.4, 6.2 |  |
| [corollary](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2220) | 따름정리 | 9.1 |  |
| [correspondence](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2220) | 대응 | 4.3, 7.2, 9.1, 10.2 |  |
| [countable](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2250) | 셀 수 있는, 가산의 | 11.3, 13.2 |  |
| [countable union](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2250) | 가산합집합 | 13.2 |  |
| [counterexample](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2280) | 반례 | 3.3, 12.1 |  |
| [covariant](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2280) | 공변 | 11.3 |  |
| [cover](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2280) | 덮개 | 1.1, 1.2, 2.2, 4.3, 9, 10.1, 11.3 |  |
| [covering](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2280) | 덮개, 피복 | 11.3, 12.2 |  |
| [Cramer’s rule](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2280) | 크레이머의 규칙 | 10.4 |  |
| [cube](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2310) | 정육면체, 입방체 | 9.1 |  |
| [curve](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2340) | 곡선 | 1.2 |  |
| [cycle](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2370) | 순환, 사이클, 순환치환 | 9.1 |  |
| [cycles](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2370) | 윤체 | 9.1 |  |
| [cyclic permutation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2370) | 순환치환 | 9.1 |  |
| [decrease](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2460) | 감소 | 5.4, 7.3 |  |
| [definition](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2490) | 정의 | 1.1, 2.1, 2.2, 2.3, 2.4, 2.5, 3.1, 3.2, 3.3, 3.4, 3.6, 4.1, 4.2, 4.3, 5.1, 5.2, 5.4, 6.1, 6.2, 6.3, 7.1, 7.2, 7.3, 8.1, 8.2, 9.1, 9.2, 10.2, 10.3, 10.4, 11.1, 11.2, 11.3, 12.1, 12.2, 13.3 |  |
| definitional equality |  | 2.2, 2.3, 9.1, 9.2 |  |
| [degree](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2490) | 도, 차(수) | 9.2 |  |
| [denominator](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2520) | 분모 | 3.2, 5.2, 7.3 |  |
| [dense](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2520) | 조밀한, 촘촘한 | 11.3 |  |
| [dense subset](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2520) | 조밀한 부분집합 | 11.3 |  |
| [dependent](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2550) | 종속인 | 1.2, 4.2, 8.2, 9.1 |  |
| dependent type theory |  | 1.2 |  |
| [derivative](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2550) | 도함수 | 12, 12.1, 12.2, 13.1 |  |
| [determinant](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2580) | 행렬식 | 10.4 |  |
| [diagonal](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2580) | 대각 | 6.2 |  |
| [diagram](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2610) | 도표, 다이어그램 | 4.3 |  |
| [difference](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2610) | 차(분), 차집합 | 1.2, 4.1, 7.1, 9.2, 10.1, 12.1 |  |
| [differentiability](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2640) | 미분가능성 | 12.1, 12.2 |  |
| [differentiable](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2640) | 미분가능한 | 12.1, 12.2 |  |
| [differentiable function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2640) | 미분가능(한) 함수 | 12.2 |  |
| [differential](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2640) | 미분 | 12, 12.1, 12.2 |  |
| [differential calculus](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2640) | 미분법, 미분학 | 12, 12.1, 12.2 |  |
| [differentiation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2640) | 미분 | 12, 12.2, 13.1 |  |
| [dimension](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2670) | 차원 | 10.4 |  |
| [direct image](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2670) | 직상 | 8.3, 9.1, 11.1, 11.3 |  |
| [direct product](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2670) | 직적, 직접곱 | 10.1, 10.4 |  |
| [direct sum](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2670) | 직합 | 10.1, 10.2, 10.4 |  |
| [discrete](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2730) | 이산(의) | 6, 6.3, 7.2 |  |
| [discrete topology](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2760) | 이산위상 | 7.2 |  |
| [disjoint](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2760) | 서로소(인) | 4.3, 6.2, 9.1, 13.2 |  |
| [disjoint union](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2760) | 분리합집합, 서로소인 합집합 | 6.2, 13.2 |  |
| [disjunction](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2760) | 논리합 | 2.4, 3.3, 3.5 |  |
| [disjunctive](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2760) | 논리합의 | 4.1 |  |
| [distance](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2760) | 거리 | 2.5, 3.6, 11.2, 11.3, 12.2 |  |
| [distance function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2760) | 거리함수 | 2.5, 11.2, 12.2 |  |
| [distributive](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2790) | 분배적인 | 2.5 |  |
| [distributive lattice](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2790) | 분배격자 | 2.5 |  |
| [distributivity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2790) | 분배성 | 2.1, 2.5, 5.2 |  |
| [divide](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2820) | 나누다 | 2.4, 3, 5.1, 5.3, 7.3, 9.1 |  |
| [divisibility](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2820) | 나누어짐 | 2.4, 2.5, 3.2, 5.1 |  |
| [divisible](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2820) | 나누어지는 | 7.3 |  |
| [division](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2820) | 나눗셈 | 5.2, 5.3, 7.1, 7.3, 8.3, 10.4 |  |
| [divisor](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2820) | 약수, 인자 | 2.4, 3.5, 5.3, 5.4, 7.3, 9.2 |  |
| [domain](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2820) | 정의역, 영역 | 2.5, 3.2, 3.5, 3.6, 4.2, 5.1, 7.3, 9.2, 11 |  |
| [dominated](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2850) | 우세한, 지배된 | 13.3 |  |
| [dominated convergence](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2850) | 지배수렴 | 13.3 |  |
| [dominated convergence theorem](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2850) | 지배수렴정리 | 13.3 |  |
| [dot product](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2850) | 내적, 스칼라곱 | 10.4 |  |
| [dual](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2910) | 쌍대 | 7.2, 11.1 |  |
| [edge](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2970) | 변, 모서리 | 6.2 |  |
| [eigenspace](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2970) | 고유공간 | 10.3 |  |
| [eigenvalue](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2970) | 고유값 | 10.3 |  |
| [eigenvector](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=2970) | 고유벡터 | 10.3 |  |
| [element](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3000) | 원소, 원 | 2.2, 2.4, 2.5, 3.1, 3.5, 4.1, 4.2, 4.3, 5.1, 5.2, 5.3, 6, 6.1, 6.2, 6.3, 7.1, 7.2, 7.3, 8.1, 8.2, 8.3, 9.1, 9.2, 10.1, 10.2, 10.3, 10.4, 11.1, 12.2, 13.2 |  |
| [elementary function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3000) | 기본함수 | 13.1 |  |
| [embedding](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3060) | 매장, 매입 | 9.1 |  |
| [empty set](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3060) | 공집합 | 4.1, 5.3, 6.1, 7.2, 11.1 |  |
| [endomorphism](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3060) | 자기준동형사상 | 9.2, 10.3, 10.4 |  |
| [entry](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3090) | 성분 | 1.2, 7.3, 9, 10.4 |  |
| [equal](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3120) | 같다 | 2.1, 2.2, 2.4, 2.5, 3.1, 3.3, 3.6, 4.1, 4.2, 4.3, 5.1, 5.3, 6.1, 7.1, 7.2, 7.3, 8.1, 9.1, 9.2, 10.2, 11, 11.2, 13.3 |  |
| [equality](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3120) | 등식, 상등 | 2.2, 2.3, 2.4, 3.6, 5.3, 6.1, 9.1, 9.2, 10.1, 11.1 |  |
| [equation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3120) | 방정식 | 2.2, 2.3, 2.5, 3, 3.2, 3.3, 3.5, 3.6, 4.1, 4.2, 4.3, 5.1, 5.2, 5.4, 7.1 |  |
| [equilateral triangle](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3150) | 정삼각형 | 7.1 |  |
| [equivalence](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3150) | 동치 | 2.3, 3.3, 3.5, 4.2, 5.3, 6.2, 7.2, 9.1, 10.4 |  |
| [equivalence relation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3150) | 동치관계 | 7.2, 9.1, 10.4 |  |
| [equivalent](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3150) | 동치(인), 등가(인) | 2.3, 2.5, 3.3, 3.4, 4.1, 4.2, 4.3, 5.3, 6.2, 7.2, 7.3, 9.1, 10.4, 11.1, 11.2, 11.3, 13.1 |  |
| [Euclidean algorithm](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3210) | 유클리드의 알고리즘, 유클리드의 호제법 | 7.3 |  |
| [Euclidean domain](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3210) | 유클리드 영역 | 7.3 |  |
| [evaluation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3240) | 값매김, 부치 | 10.4 |  |
| [eventually](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3240) | 결과적으로, 궁극적으로 | 3.3, 3.6, 4.3, 11.1 |  |
| [existence](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3270) | 존재 | 3.2, 8.1, 9.2, 10.4, 11.3 |  |
| [existential quantifier](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3270) | 존재기호 | 3.2, 3.4, 3.5, 4.1, 4.2, 9.1, 9.2 |  |
| [expectation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3300) | 기대값, 평균값 | 2.1 |  |
| [explicit](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3300) | 명시적 | 2.5, 3.2, 3.3, 3.5, 5.4, 7.1, 7.2, 7.3, 8.1, 10.1, 10.4, 11 |  |
| [exponent](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3300) | 지수 | 2.4 |  |
| [expression](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3330) | 식 | 1.1, 1.2, 2.1, 2.2, 2.3, 2.4, 3.1, 3.2, 3.4, 3.5, 3.6, 4, 4.1, 4.2, 4.3, 5.1, 5.2, 5.3, 6.1, 7.2, 8.2, 9.1, 9.2 |  |
| [extension](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3330) | 확대, 확장 | 11.3 |  |
| [face](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3390) | 면 | 7.3 |  |
| [fact](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3390) | 사실 | 1.2, 2.1, 2.2, 2.3, 2.4, 2.5, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4.1, 4.2, 4.3, 5.1, 5.2, 5.3, 5.4, 6.1, 6.2, 7.1, 7.2, 7.3, 8.1, 8.3, 9.1, 9.2, 10.1, 10.2, 10.4, 11.1, 11.3, 12.1, 13.2 |  |
| [factor](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3390) | 인자, 인수 | 5.1, 5.3, 7.3 |  |
| [factorial](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3390) | 차례곱, 계승 | 5.2, 5.3, 5.4 |  |
| [factorial function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3390) | 차례곱함수, 계승함수 | 5.2, 5.3, 5.4 |  |
| [factorization](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3390) | 인수분해 | 5.1, 7.3 |  |
| [family](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3420) | 족, 모임 | 9.2, 10.1, 10.2, 10.4, 11.1, 11.3, 12.2 |  |
| [family of sets](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3420) | 집합족, 집합의 모임 | 11.1 |  |
| [Fibonacci number](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3450) | 피보나치 수 | 5.4 |  |
| [field](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3450) | 장, 체, 마당 | 1.1, 2.2, 3.2, 7.1, 7.2, 7.3, 8.1, 8.2, 8.3, 9.1, 10.1, 10.2, 10.4, 12.2 |  |
| [figure](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3450) | 도형, 그림 | 1.2, 2.1, 3.1, 4.3, 7.2 |  |
| [filter](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3450) | 필터 | 3.6, 11, 11.1, 11.2, 11.3, 13.2 |  |
| [finite](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3480) | 유한(의) | 4.3, 5.1, 5.2, 5.3, 6, 6.1, 6.3, 7.3, 9.1, 9.2, 10.4, 11.1, 11.3, 13.1, 13.2, 13.3 |  |
| [finite covering](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3480) | 유한덮개 | 11.3 |  |
| [finite group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3510) | 유한군 | 9.1 |  |
| [finite interval](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3510) | 유한구간 | 13.1 |  |
| [finite product](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3510) | 유한곱 | 5.2, 7.3 |  |
| [finite set](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3510) | 유한집합 | 5.1, 5.2, 5.3, 6, 6.1, 9.2, 10.4 |  |
| [finite sum](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3540) | 유한합 | 5.2, 6, 6.1 |  |
| [first isomorphism theorem](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3540) | 제1동형정리 | 9.1, 9.2 |  |
| [form](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3600) | (미분)형식 | 2.1, 2.2, 2.3, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4.3, 5.3, 5.4, 6.2, 6.3, 7.2, 7.3, 8.3, 9.1, 9.2, 10.3, 11.1, 11.3, 13.2, 13.3 |  |
| [formal](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3600) | 형식적인 | 1.1, 1.2, 3.2, 3.6, 4.3, 5.1, 5.4, 6.3, 11.3 |  |
| [formal language](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3600) | 형식언어 | 1.2 |  |
| [formula](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3630) | 공식 | 5.4, 6.3, 9.2, 13.3 |  |
| [fraction](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3660) | 분수 | 5.1 |  |
| [free group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3690) | 자유군 | 9.1 |  |
| [Fubini’s theorem](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3750) | 푸비니(의) 정리 | 13.3 |  |
| [function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3750) | 함수 | 2.3, 2.4, 2.5, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4, 4.1, 4.2, 4.3, 5.1, 5.2, 5.3, 5.4, 6, 6.1, 6.2, 6.3, 7.1, 7.2, 7.3, 8.2, 8.3, 9.1, 9.2, 10.1, 10.4, 11, 11.1, 11.2, 11.3, 12, 12.1, 12.2, 13.1, 13.2, 13.3 |  |
| [functional](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3750) | 범함수 | 3.2 |  |
| [functoriality](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3780) | 함자성 | 11.3 |  |
| [fundamental theorem of calculus](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3810) | 미적분학의 기본정리 | 13.1 |  |
| [Galois connection](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3870) | 갈루아 연결 | 4.2, 7.2, 10.2, 11.1, 11.3 |  |
| [Gaussian integer](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3930) | 가우스 정수 | 3.2, 7.3, 9 |  |
| [general term](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3930) | 일반항 | 3.6 |  |
| [general topology](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3930) | 일반위상수학 | 11.3 |  |
| [generalization](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3930) | 일반화 | 7.1, 10.4, 11.2, 13.2 |  |
| [generating function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=3990) | 생성함수 | 6 |  |
| [geometry](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4020) | 기하(학) | 9.2 |  |
| goal |  | 1.1, 1.2, 2.1, 2.2, 2.3, 2.4, 2.5, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4.1, 4.2, 4.3, 5.1, 5.2, 5.3, 5.4, 7.2, 7.3, 10.1, 10.2, 10.4, 11.2, 11.3 |  |
| [graph](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4050) | 그래프, 그림 | 6.2, 7.2, 10.4 |  |
| [greater than](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4080) | 더 큰 | 3.6, 5.1, 5.3 |  |
| [greater than or equal to](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4080) | 이상 | 3.6, 5.1, 5.3 |  |
| [greatest common divisor](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4080) | 최대공약수, 최대공약원 | 2.4, 7.3 |  |
| [greatest element](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4080) | 최대원소 | 2.4 |  |
| [greatest lower bound](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4080) | 하한, 최대하계 | 2.5 |  |
| [group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4110) | 군 | 1.1, 1.2, 2.2, 2.5, 4, 4.2, 7.2, 8, 8.1, 9, 9.1, 9.2, 10.1, 10.4, 11.1, 12.2 |  |
| [group action](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4110) | 군의 작용 | 9.1 |  |
| [group presentations](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4110) | 군의 표현 | 9.1 |  |
| [hierarchy](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4260) | 계층(구조) | 7.1, 7.2, 7.3, 8, 8.1, 8.2, 8.3, 9, 9.1, 10.1, 10.2, 10.4 |  |
| [hypothesis](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4440) | 가설, 가정 | 1.2, 2.2, 2.3, 2.4, 3.1, 3.2, 3.3, 3.4, 3.5, 4.2, 4.3, 5.2, 5.3, 5.4, 10.1 |  |
| [ideal](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4470) | 아이디얼 | 9.2, 10.1 |  |
| [identity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4470) | (항)등식, 항등원, 단위원 | 2.1, 2.2, 2.4, 2.5, 3.1, 4.1, 4.2, 5.1, 5.2, 5.3, 5.4, 6.1, 6.2, 7.2, 7.3, 8.2, 9, 9.1, 10.1, 10.4, 11.3 |  |
| [identity element](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4470) | 항등원, 단위원 | 7.2 |  |
| [identity function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4470) | 항등함수 | 5.3, 7.2, 8.2, 11.3 |  |
| [image](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4470) | 상, 영상 | 4.2, 4.3, 5.2, 6.1, 8.3, 9.1, 9.2, 10.2, 10.4, 11.1, 11.3 |  |
| [imaginary part](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4500) | 허수부분 | 7.3 |  |
| [implication](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4500) | 함의, 내포 | 2.3, 2.4, 3.1, 3.3, 10.2, 11.3 |  |
| [implicit](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4500) | 암시적 | 2.2, 2.3, 2.4, 3.1, 3.3, 3.5, 3.6, 6.1, 7.2, 9.1, 10.1, 11.2, 12.2 |  |
| implicit argument |  | 2.2, 3.1, 7.2, 9.1, 10.1, 11.2 |  |
| [implicit function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4500) | 음함수 | 12.2 |  |
| [inclusion](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4530) | 포함관계 | 2.5, 4.1, 4.2, 9.1, 9.2, 10.1, 10.2, 11.1, 11.3 |  |
| [independence](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4560) | 독립, 독립성 | 3.1 |  |
| [independent set](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4590) | 독립집합 | 10.4 |  |
| [indeterminate](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4590) | 부정원, 부정 | 9.2 |  |
| [index](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4590) | 지표, 첨수 | 1.2, 2.1, 2.2, 2.3, 2.4, 2.5, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4.1, 4.2, 5.3, 8, 8.1, 9.1, 9.2, 10.1, 10.2, 10.4, 11, 11.1, 11.2, 11.3, 12, 12.1, 12.2, 13, 13.1, 13.2 |  |
| [induced](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4620) | 유도된 | 11.3 |  |
| [induction](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4650) | 귀납(법) | 5.1, 5.2, 5.3, 5.4, 6, 6.1, 6.3, 7.1, 9.2, 10.2 |  |
| [inductive definition](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4650) | 귀납적 정의 | 6.3 |  |
| [inequality](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4650) | 부등식 | 2.3, 2.4, 3, 3.3, 3.5, 3.6, 6.2, 6.3, 8.1, 11.1 |  |
| [inference](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4650) | 추리, 추론 | 6.1, 7.2, 9.1 |  |
| [infimum](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4650) | 하한, 최대하계 | 2.5, 8.3, 9.1, 9.2, 10.2, 11.2, 13.2 |  |
| [infinite](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4650) | 무한(의), 무한대 | 4.3, 6.3, 10.4, 11.1, 11.2 |  |
| [infinite limit](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4650) | 무한극한 | 11.1 |  |
| [infinity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4680) | 무한대 | 5.1, 11, 11.1, 13.3 |  |
| [informal proof](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4680) | 비정형증명 | 4.3, 5.4 |  |
| [injection](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4710) | 단사, 일대일 사상 | 8.3 |  |
| [injective](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4710) | 단사(의) | 3.1, 4.2, 4.3, 5.2, 8.2, 8.3, 9.1, 11.3 |  |
| [injective function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4710) | 단사함수, 일대일 함수 | 3.1 |  |
| [injective map](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4710) | 일대일사상, 단사사상 | 11.3 |  |
| instance |  | 2.1, 2.2, 2.5, 3.1, 3.3, 3.6, 4.2, 5.2, 5.3, 6.3, 7, 7.1, 7.2, 7.3, 8, 8.1, 8.2, 8.3, 9, 9.1, 9.2, 10.1, 10.2, 10.4, 11, 11.1, 11.2, 11.3, 12.1 |  |
| [integer](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4770) | 정수 | 2.2, 2.5, 3.1, 3.2, 5.1, 5.3, 6.2, 7.2, 7.3, 8.1, 9 |  |
| [integrable](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4770) | 적분가능(한), 적분할 수 있는 | 13.3 |  |
| [integral](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4770) | 적분 | 3.5, 13.1, 13.2, 13.3 |  |
| [integral domain](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4770) | 정역 | 3.5 |  |
| [integration](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4800) | 적분 | 12, 13, 13.1, 13.2, 13.3 |  |
| [interior](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4800) | 내부, 안의 | 7.1 |  |
| [internal direct sum](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4830) | 내직합, 내직접합 | 10.2 |  |
| [intersection](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4860) | 교집합, 공통집합 | 2.5, 4.1, 4.2, 6.1, 7.2, 8.3, 9.1, 10.2, 11.1, 11.3, 13.2 |  |
| [interval](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4860) | 구간 | 5.3, 11.1, 11.2, 13.1 |  |
| [inverse](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4890) | 역원, 역, 역수 | 2.2, 4.2, 4.3, 6.2, 7.2, 8.1, 9.1, 9.2, 10.1, 10.4, 12.2, 13.1 |  |
| [inverse function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4890) | 역함수 | 4.2, 7.2, 9.1, 10.1, 12.2 |  |
| [inverse function theorem](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4890) | 역함수정리 | 12.2 |  |
| [inverse operation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4890) | 역연산 | 7.2 |  |
| [invertible matrix](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4920) | 정칙행렬, 가역행렬 | 10.4 |  |
| [irreducible](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4920) | 기약(의), 나눌 수 없는 | 5.1, 7.3 |  |
| [irreducible element](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4950) | 기약원 | 7.3 |  |
| [isomorphic](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=4980) | 동형(인) | 7.2, 9.1, 10.4 |  |
| [isomorphism](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5010) | 동형사상 | 9.1, 9.2, 10.1, 10.4, 12.2 |  |
| [join](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5070) | 이음, 결합 | 2.5, 7.2 |  |
| [kernel](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5130) | 핵 | 9.1, 10.2, 10.3 |  |
| [lattice](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5190) | 격자 | 2.5, 6.1, 6.2, 7, 7.2, 8.3, 9.1, 9.2, 10.2, 11.1, 11.3 |  |
| [lattice point](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5220) | 격자점 | 6.2 |  |
| [least common multiple](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5250) | 최소공배수 | 2.4 |  |
| [least upper bound](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5250) | 최소상계, 상한 | 2.5 |  |
| [left multiplication](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5280) | 좌측곱셈 | 9.1 |  |
| [left side](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5280) | 좌변, 왼쪽변 왼쪽정칙치환작용 | 5.1 |  |
| [left translation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5280) | 좌평행이동, 왼쪽평행이동 | 9.1 |  |
| [lemma](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5310) | 보조정리 | 2, 2.2, 2.3, 2.4, 3.1, 3.3, 3.4, 3.6, 4.1, 5.3, 6.3, 7.3, 8.1, 8.2, 8.3, 9.1, 9.2, 10.1, 10.2, 10.3, 10.4, 11, 11.1, 11.2, 11.3, 12.1, 13.2, 13.3 |  |
| [less than](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5310) | 미만 | 2.4, 2.5, 3.1, 3.3, 5.2, 5.3, 7.3, 9.2 |  |
| [less than or equal to](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5310) | 이하 | 2.4, 5.3, 7.3 |  |
| [limit](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5370) | 극한(값), 한계 | 3.6, 8.1, 11, 11.1, 11.2, 11.3 |  |
| [linear](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5400) | 선형의, 일차의 | 2.2, 2.3, 2.5, 3.3, 3.6, 5.4, 6.1, 7.2, 9.2, 10, 10.1, 10.2, 10.3, 10.4, 11.2, 12.2 |  |
| [linear combination](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5400) | 일차결합 | 10.2, 10.4 |  |
| [linear equation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5400) | 선형방정식, 일차방정식 | 3.3 |  |
| [linear order](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5430) | 선형순서 | 3.6, 6.1 |  |
| [linear subspace](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5430) | 선형부분공간 | 2.5, 10.2, 10.4 |  |
| [linearity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5460) | 선형성 | 7.1, 10.1 |  |
| [linearly independent](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5460) | 일차독립인 | 10.4 |  |
| [local inverse](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5490) | 국소역사상 | 12.2 |  |
| [logarithm](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5550) | 로그 | 2.3 |  |
| [logical connective](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5550) | 논리연결자 | 2.5 |  |
| [logical operation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5550) | 논리연산 | 3.4 |  |
| [lower bound](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5610) | 하계 | 2.5, 3.1, 3.2, 5.2 |  |
| [map](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5640) | 사상 | 3.1, 4.3, 6.2, 6.3, 7.1, 7.3, 8.3, 9.1, 9.2, 10.1, 10.2, 10.3, 10.4, 11.1, 11.3, 12.2 |  |
| [mathematical structure](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5700) | 수학적 구조 | 2.2, 8.2, 11 |  |
| [mathematics](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5700) | 수학 | 1.1, 1.2, 3.2, 3.6, 4, 6, 6.1, 6.3, 7, 7.2, 7.3, 8, 9.1, 10.4, 11 |  |
| [matrix](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5700) | 행렬 | 2.2, 7.2, 9.2, 10.1, 10.4 |  |
| [maximum](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5730) | 최대(값) | 3.6, 5.3, 6, 6.1, 11.2 |  |
| [maximum element](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5730) | 최대원소 | 6.1 |  |
| [mean](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5760) | 평균, 평균값 | 2.2, 2.3, 2.5, 3.1, 3.2, 3.3, 4.1, 4.3, 5.1, 5.2, 5.3, 5.4, 6.3, 7.2, 8.1, 9.1, 10.4, 11.1, 11.3, 12.1, 12.2, 13.3 |  |
| [mean value](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5790) | 평균값 | 12.1 |  |
| [mean value theorem](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5790) | 평균값(의) 정리 | 12.1 |  |
| [measurability](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5790) | 가측성 | 13.2 |  |
| [measurable](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5790) | 가측인, 잴 수 있는 | 13.2, 13.3 |  |
| [measurable set](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5790) | 가측집합 | 13.2 |  |
| [measurable space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5790) | 가측공간 | 13.3 |  |
| [measure](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5820) | 측도, 약수 | 1.1, 5.4, 7.3, 11.1, 12, 13, 13.2, 13.3 |  |
| [measure theory](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5820) | 측도론 | 1.1, 11.1, 12, 13, 13.2 |  |
| [measure zero](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5820) | 측도가 영(인) | 11.1 |  |
| [meet](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5820) | 만남 | 2.5, 3.2, 4.2, 7.2 |  |
| [metric](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5880) | 거리, 계량 | 2.5, 7.2, 11, 11.1, 11.2, 11.3, 12.2 |  |
| [metric space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5880) | 거리공간 | 2.5, 7.2, 11, 11.1, 11.2, 11.3, 12.2 |  |
| [midpoint](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5880) | 중점, 중앙계급값 | 7.1 |  |
| [minimum](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5910) | 최소(값) | 6, 6.1, 11.2 |  |
| [model](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5970) | 모형, 모델 | 4.1, 10.4, 11 |  |
| [module](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5970) | 가군, 모듈 | 8.1, 9.2, 10.1, 10.2 |  |
| [modulo](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5970) | 법 | 2.1, 2.3, 5.3, 7.2 |  |
| [modus ponens](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=5970) | 연역추론 | 2.3 |  |
| [monoid](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6000) | 단위원(이) 있는 반군, 모노이드 | 3.1, 4.1, 5.1, 8.1, 8.2, 8.3, 9.1, 9.2 |  |
| [monotone](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6000) | 단조의 | 3.1, 11.1 |  |
| [monotone function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6000) | 단조함수 | 3.1 |  |
| [monotonicity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6030) | 단조성 | 3.1 |  |
| [morphism](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6030) | 사상 | 7.2, 8.2, 8.3, 9.1, 9.2, 10.1, 12.2 |  |
| [multilinear](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6030) | 다중선형 | 12.2 |  |
| [multilinear map](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6060) | 다중선형사상 | 12.2 |  |
| [multiple](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6060) | 배수, 다중, 중복 | 2.1, 2.4, 3.5, 4.1, 5.1, 5.4, 6.1, 7, 7.1, 8.1, 9.1 |  |
| [multiplication](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6060) | 곱셈, 승법 | 2.1, 2.2, 2.4, 3.1, 3.5, 3.6, 5.2, 7.1, 7.2, 7.3, 8.1, 9.1, 9.2, 10.1, 10.2, 10.4, 12.2 |  |
| [multiplicative group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6090) | 곱셈군 | 2.2 |  |
| [multiplicity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6090) | 중복도 | 5.1, 9.2 |  |
| [multivariate](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6090) | 다변량 | 9.2 |  |
| namespace |  | 2.2, 4.1, 5.2, 5.4, 6.1, 6.2, 6.3, 7.1, 7.3, 9.2, 10.1, 10.2, 10.3, 10.4, 11.1, 11.2 |  |
| [natural number](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6150) | 자연수 | 2.1, 2.2, 2.4, 2.5, 3.1, 3.6, 4, 4.1, 5.1, 5.2, 5.3, 5.4, 6.1, 7.1, 7.3, 8.1, 9.1, 9.2, 10.4, 11.1, 11.3, 12.2 |  |
| [negation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6150) | 부정(명제) | 2.2, 3.3, 3.4, 7.2, 10.1 |  |
| [negative](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6150) | 마이너스의, 음의 | 11 |  |
| [neighborhood](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6180) | 근방 | 11.1, 11.2, 11.3 |  |
| [net](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6210) | 그물, 망 | 2.1, 2.2, 2.4 |  |
| [neutral element](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6210) | 중립원소 | 9.1 |  |
| [nonnegative integer](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6300) | 음이 아닌 정수 | 7.3 |  |
| [nontrivial](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6300) | 자명하지 않은 | 3.5, 4.3, 5.1, 5.3, 7.3, 11.1 |  |
| [norm](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6330) | 노름 | 2.3, 3.2, 7.3, 11.2, 12.2 |  |
| [normal](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6330) | 법선, 정규 | 9.1 |  |
| [normal subgroup](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6360) | 정규부분군 | 9.1 |  |
| [normality](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6360) | 정규성 | 9.1 |  |
| [normed space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6390) | 노름공간 | 11.2, 12, 12.2 |  |
| [not less than](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6390) | 이상 | 3.3 |  |
| [notation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6390) | 기호, 표기법 | 2.2, 3.1, 3.2, 3.3, 3.6, 4, 4.1, 5.1, 5.2, 5.3, 5.4, 6.1, 6.2, 6.3, 7.1, 7.2, 7.3, 8.1, 8.3, 9.1, 9.2, 10.1, 10.2, 10.4, 11.1, 11.2, 11.3, 12.2, 13.2, 13.3 |  |
| [number](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6390) | 수 | 1.1, 2.1, 2.2, 2.3, 2.4, 2.5, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4, 4.1, 5, 5.1, 5.2, 5.3, 5.4, 6.1, 6.2, 7.1, 7.2, 7.3, 8.1, 9.1, 9.2, 10.4, 11.1, 11.2, 11.3, 12, 12.2 |  |
| [number theory](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6420) | (정)수론 | 1.1, 5 |  |
| [numeral](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6420) | 숫자(의) | 5.2 |  |
| [numerator](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6420) | 분자 | 7.3 |  |
| [object](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6420) | 목적 | 1.2, 2.1, 2.2, 3.1, 3.2, 3.3, 4, 4.1, 5.2, 6, 6.3, 7.1, 7.2, 7.3, 8.2, 8.3, 9.1, 10.1, 10.2, 10.4 |  |
| [odd number](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6450) | 홀수 | 5.1 |  |
| [onto](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6480) | 위로의 | 9.1, 10.2 |  |
| [open](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6480) | 열린 | 1.1, 2.2, 4.1, 6.1, 6.2, 6.3, 7.1, 7.2, 9.2, 10.1, 10.4, 11.1, 11.2, 11.3, 13.3 |  |
| [open cover](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6510) | 열린 덮개 | 11.3 |  |
| [open interval](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6510) | 개구간, 열린 구간 | 11.1 |  |
| [open neighborhood](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6510) | 열린 근방 | 11.3 |  |
| [open set](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6510) | 개집합, 열린 집합 | 7.2, 11.2, 11.3, 13.3 |  |
| [operation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6510) | 연산 | 2.2, 2.3, 2.4, 2.5, 3.4, 4.1, 4.3, 5.2, 5.4, 6.1, 6.3, 7.2, 7.3, 8.1, 9, 9.1, 10.1, 10.2, 10.4, 11.1, 11.3, 12.2 |  |
| [operator](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6510) | 연산자, 작용소 | 4.2, 8.1, 12.2 |  |
| [operator norm](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6510) | 작용소노름 | 12.2 |  |
| [orbit](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6540) | 궤도 | 9.1 |  |
| [order](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6570) | 계, 순서 | 2.2, 2.4, 2.5, 3.1, 3.3, 3.4, 3.5, 3.6, 5.1, 5.2, 5.3, 6.1, 7.1, 7.2, 8.1, 8.2, 8.3, 10.4, 11.1, 11.2, 11.3, 12.2 |  |
| [order preserving function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6570) | 순서보존함수, 증가함수 | 8.2 |  |
| [order relation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6570) | 순서관계 | 2.5, 8.1, 8.3, 11.1, 11.3 |  |
| [ordered pair](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6570) | 순서쌍, 순서짝 | 7.1 |  |
| [ordered ring](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6600) | 순서환 | 2.2, 2.5, 7.2, 7.3 |  |
| [ordered set](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6600) | 순서집합 | 7.2 |  |
| [ordering](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6600) | 순서(매김) | 2.5, 5.2, 5.3, 7.2, 8.2 |  |
| [pair](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6750) | 쌍, 짝 | 2.4, 2.5, 3.3, 5.2, 6.2, 7.1, 7.2, 7.3, 9.1, 11.1 |  |
| [parameter](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6810) | 매개변수 | 5.4, 6.1, 7, 7.1, 7.2, 8.1, 8.3, 12.2 |  |
| [parity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6810) | 패리티, 홀짝성 | 1.2 |  |
| [partial order](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6840) | 반순서, 부분순서 | 2.5, 3.4, 3.6, 7.2, 8.1, 8.3 |  |
| [partially ordered set](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6840) | 반순서집합, 부분순서집합 | 7.2 |  |
| [partition](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6870) | 가름, 분할 | 9.1 |  |
| [path](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6870) | 경로 | 8.1 |  |
| [permutation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6930) | 순열, 치환 | 5.1, 9.1 |  |
| [permutation group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6930) | 치환군 | 9.1 |  |
| [pigeonhole principle](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=6990) | 비둘기집(의) 원리 | 6.2 |  |
| [plane](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7020) | 평면 | 6.2, 11.1 |  |
| [point](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7050) | 점 | 1.1, 1.2, 2.1, 2.2, 3.2, 3.6, 4.1, 6.2, 7.1, 7.2, 8.1, 9, 9.1, 9.2, 10.1, 10.4, 11.1, 11.2, 11.3, 12.1, 12.2, 13.3 |  |
| [point at infinity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7050) | 무한원점 | 13.3 |  |
| [pointwise bounded](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7050) | 점마다 유계 | 12.2 |  |
| [pointwise convergence](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7050) | 점마다 수렴 | 11.3 |  |
| [polynomial](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7110) | 다항식, 다항함수 | 7.2, 9.2, 10.3 |  |
| [polynomial function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7110) | 다항함수 | 9.2 |  |
| [positive](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7140) | 양의 | 2.5, 4.2, 5.1, 6.2, 7.1, 7.3, 11, 11.1, 11.2, 13.3 |  |
| [positive integer](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7170) | 양의 정수 | 6.2 |  |
| [power](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7200) | 거듭제곱, 멱 | 4.2, 5.1, 7.2, 10.4 |  |
| [power set](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7200) | 멱집합 | 4.2 |  |
| [predecessor](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7230) | 앞의 원소 | 5.2 |  |
| [predicate](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7230) | 술어 | 3.1, 3.2, 3.3, 4.1, 4.2, 5.1, 5.3, 6.1, 6.2, 8.2, 8.3, 9.1, 9.2, 10.2, 10.3, 11.1, 11.3, 12.2 |  |
| [preimage](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7230) | 원상 | 4.2, 4.3, 9.1, 10.2, 11.1, 11.3 |  |
| [presentation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7260) | 표시, 표현 | 9.1 |  |
| [prime](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7260) | 소, 소수 | 2.1, 5.1, 5.3, 5.4, 6.1, 7.3, 8.1, 10.1, 10.2, 10.3 |  |
| [prime divisor](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7260) | 소인수 | 5.3, 5.4 |  |
| [prime factor](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7260) | 소인수 | 5.1, 5.3 |  |
| [prime factorization](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7260) | 소인수분해 | 5.1 |  |
| [prime number](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7260) | 소수 | 5.1, 5.3 |  |
| [prime polynomial](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7260) | 소다항식 | 10.3 |  |
| [primitive](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7260) | 원시(의) | 3.2, 4, 4.3 |  |
| [principal](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7290) | 주요한 | 11.1 |  |
| [principal filter](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7290) | 주필터 | 11.1 |  |
| [product](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7380) | 곱, 적 | 3.2, 5.1, 5.2, 5.3, 6, 6.1, 7.1, 7.2, 7.3, 8.1, 9.1, 9.2, 10.1, 10.4, 11.1, 11.2, 11.3, 13.3 |  |
| [product topology](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7380) | 곱위상, 적위상 | 11.3 |  |
| [projection](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7410) | 사영, 투영 | 5.1, 7.1, 9.1, 9.2, 10.1, 10.2, 11.2, 11.3 |  |
| [projection map](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7410) | 사영함수 | 11.3 |  |
| [proof](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7440) | 증명 | 1.1, 1.2, 2.1, 2.2, 2.3, 2.4, 2.5, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4.1, 4.2, 4.3, 5, 5.1, 5.2, 5.3, 5.4, 6.1, 6.2, 6.3, 7.1, 7.2, 7.3, 8.1, 8.3, 9.1, 9.2, 10.1, 10.2, 10.4, 11.1, 11.2, 11.3, 12.1 |  |
| proof state |  | 1.2, 2.1 |  |
| proof term |  | 1.2, 2.1, 2.2, 2.3, 3.1, 3.2, 3.3, 3.4, 3.5, 4.1, 4.2, 5.1, 7.1, 11.2 |  |
| [property](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7470) | 특성, 성질 | 2.2, 2.4, 2.5, 3.1, 3.2, 3.3, 3.5, 3.6, 4.1, 4.2, 5.1, 5.2, 5.3, 6.1, 7.1, 7.2, 7.3, 8.1, 8.2, 9.1, 9.2, 10.1, 10.2, 10.4, 11.1, 11.2, 11.3, 12.2, 13.1, 13.2 |  |
| [proposition](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7470) | 명제 | 1.2, 3.1, 3.3, 3.4, 3.5, 4.1, 7.1 |  |
| [pullback](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7500) | 당김 | 9.1, 11.1 |  |
| [quantifier](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7560) | 한정기호 | 2.3, 2.4, 3.1, 3.2, 3.3, 3.4, 3.5, 4.1, 4.2, 5.3, 5.4, 7.2, 9.1, 9.2, 11.1 |  |
| [quotient](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7650) | 상, 몫 | 5.1, 7.3, 8.3, 9.1, 9.2, 10.2, 10.4, 11.3 |  |
| [quotient group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7650) | 상군, 몫군 | 9.1 |  |
| [quotient ring](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7650) | 상환, 몫환 | 9.2 |  |
| [quotient space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7650) | 상공간, 몫공간 | 10.2 |  |
| [quotient topology](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7650) | 상위상, 몫위상 | 11.3 |  |
| [quotient vector space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7650) | 상벡터공간 | 10.2 |  |
| [radius](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7680) | 반지름 | 11.2 |  |
| [range](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7710) | 치역, 범위 | 3.1, 5.3, 6.2, 9.1, 10.2 |  |
| [rank](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7710) | 계수, 차수 | 10.4 |  |
| [rational number](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7740) | 유리수 | 2.2, 5.1, 11.1 |  |
| [rational numbers](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7770) | 유리함수, 분수들 | 2.2, 5.1, 11.1 |  |
| [real number](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7770) | 실수 | 2.1, 2.2, 2.3, 2.4, 2.5, 3.1, 3.2, 3.4, 3.5, 3.6, 4, 5.1, 5.3, 5.4, 7.1, 7.3, 8.1, 10.4, 11.1, 11.2, 12, 12.2 |  |
| [rectangle](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7830) | 직사각형 | 6.2 |  |
| [recursion](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7830) | 반복, 되풀이 | 5.2, 5.3, 5.4, 6, 6.1, 6.3, 7.1 |  |
| [recursive](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7830) | 되풀이하는, 귀납적 | 3.2, 4.3, 5.2, 5.4, 6.3, 7.1, 7.2 |  |
| [recursive definition](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7830) | 귀납적 정의 | 4.3, 5.2, 5.4 |  |
| [recursive function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7860) | 귀납적 함수 | 5.4, 7.1 |  |
| [reducible](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7860) | 약분가능 | 8.1 |  |
| [reduction](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7860) | 축소, 약분 | 3.1, 4.1 |  |
| [reflexive](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7890) | 반사적 | 2.5, 3.4, 7.2 |  |
| [reflexivity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7890) | 반사성 | 2.2, 2.4, 3.1, 3.4, 11.2 |  |
| [relation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=7980) | 관계 | 2.4, 2.5, 3.1, 3.4, 4, 4.1, 4.2, 6.2, 7.2, 8.1, 8.3, 9.1, 9.2, 10.2, 10.4, 11.1, 11.3, 12.2 |  |
| [relatively prime](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8010) | 서로소, 서로 나눌 수 없는 | 10.3 |  |
| [remainder](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8010) | 나머지, 잔차 | 5.2, 5.3, 7.3, 9.2 |  |
| [remainder theorem](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8010) | 나머지정리 | 9.2 |  |
| [representation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8040) | 표현 | 4.2, 5.2, 7.1, 7.2, 10.4 |  |
| [restriction](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8070) | 제한 | 11.2 |  |
| rewrite |  | 1.2, 2.1, 2.2, 2.3, 3.2, 3.4, 3.6, 4.1, 4.2, 5.3, 5.4, 6.2, 8.1, 10.2, 11.1 |  |
| [right angle](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8130) | 직각 | 3.2 |  |
| [right inverse](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8160) | 오른쪽역원, 우역원 | 4.2, 4.3 |  |
| [right side](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8160) | 우변, 오른쪽변 | 2.1, 3.2 |  |
| [ring](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8160) | 환 | 2.1, 2.2, 2.5, 3.2, 3.5, 4.3, 5.1, 7, 7.2, 7.3, 8, 8.1, 8.2, 9, 9.1, 9.2, 10.1, 10.4 |  |
| [Rolle’s theorem](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8190) | 롤(의) 정리 | 12.1 |  |
| [root](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8190) | 해, 근 | 5.1, 6.1, 6.3, 7.3, 8.1, 9.2, 10.1 |  |
| [row](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8220) | 행 | 6.2, 10.4 |  |
| [row vector](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8220) | 행벡터 | 10.4 |  |
| [scalar](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8280) | 스칼라 | 7.1, 8.1, 9.2, 10.1, 10.2, 10.3, 10.4, 12.2 |  |
| [scalar multiplication](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8280) | 스칼라곱 | 7.1, 8.1, 9.2, 10.1, 10.2, 10.4, 12.2 |  |
| [segment](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8370) | 선분, 곡선조각 | 11.2 |  |
| [separation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8460) | 분리 | 11.3 |  |
| [sequence](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8460) | 수열, 열 | 3.1, 3.6, 4.1, 4.3, 8.1, 11, 11.1, 11.2, 11.3 |  |
| [series](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8490) | 급수, 계열 | 9.1, 9.2 |  |
| [set](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8490) | 집합 | 2.3, 2.5, 3.1, 4, 4.1, 4.2, 4.3, 5.1, 5.2, 5.3, 6, 6.1, 6.2, 6.3, 7.1, 7.2, 7.3, 8.1, 8.3, 9.1, 9.2, 10.2, 10.4, 11, 11.1, 11.2, 11.3, 13.2, 13.3 |  |
| [set of natural numbers](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8490) | 자연수집합 | 4, 5.2, 6.1, 9.1 |  |
| [set operation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8490) | 집합연산 | 4.1 |  |
| [set theory](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8490) | 집합론 | 3.1, 4, 4.3, 11 |  |
| [sign](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8520) | 부호 | 11.2 |  |
| [signature](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8520) | 부호(차)수 | 8.1 |  |
| [simplex](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8610) | 단체 | 7.1 |  |
| simplifier |  | 1.2, 3.4, 3.6, 4.1, 4.3, 5.1, 5.2, 5.4, 7.3 |  |
| [singleton](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8640) | 한원소집합 | 5.3 |  |
| [skeleton](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8670) | 뼈대 | 7.3, 10.1, 11.2 |  |
| [solution](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8730) | 해, 풀이 | 1.1, 2.4, 5.3, 6.2, 8.2 |  |
| [space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8730) | 공간 | 2.1, 2.3, 2.5, 4, 7.2, 8.1, 8.2, 9.1, 10.1, 10.2, 10.3, 10.4, 11, 11.1, 11.2, 11.3, 12, 12.2, 13.2, 13.3 |  |
| [span](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8760) | 생성, 펼침 | 10.2 |  |
| [spanned](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8760) | 생성된 | 10.2 |  |
| [square](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8850) | 정사각형, 제곱 | 2.1, 2.2, 3.1, 3.2, 5.1, 5.2, 6.2, 7, 7.3, 8.1, 9.1, 9.2, 10.4 |  |
| [square matrix](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8850) | 정사각행렬 | 9.2, 10.4 |  |
| [square root](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8850) | 제곱근 | 5.1, 7.3 |  |
| [stabilizer](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8850) | 안정자 | 9.1 |  |
| [standard simplex](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8880) | 표준단체 | 7.1 |  |
| [statement](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=8910) | 명제 | 1.2, 2.1, 2.2, 2.3, 3, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4.2, 4.3, 5.2, 5.3, 7.2, 7.3, 8.1, 9.1, 9.2, 10.2, 10.4, 11, 11.1, 11.2, 12.1, 12.2, 13.1, 13.3 |  |
| [strict order](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9000) | 순순서 | 3.3, 3.4 |  |
| [strict partial order](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9000) | 순부분순서 | 2.5 |  |
| [structure](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9060) | 구조 | 2, 2.1, 2.2, 2.4, 2.5, 3.1, 3.6, 5.1, 6, 6.1, 6.3, 7, 7.1, 7.2, 7.3, 8, 8.1, 8.2, 8.3, 9, 9.1, 9.2, 10.1, 10.2, 10.4, 11, 11.1, 11.3, 12.2, 13.2 |  |
| [subgroup](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9090) | 부분군 | 8.3, 9.1, 9.2 |  |
| [submodule](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9090) | 부분모듈, 부분가군 | 9.2, 10.1, 10.2, 10.4 |  |
| [subring](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9120) | 부분환 | 8.3, 9.2 |  |
| [subsequence](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9120) | 부분(수)열 | 11.2, 11.3 |  |
| [subset](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9120) | 부분집합 | 2.5, 3.1, 4.1, 4.2, 6.1, 6.2, 7.2, 7.3, 11.2, 11.3 |  |
| [subspace](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9120) | 부분공간 | 2.5, 8.3, 10.2, 10.3, 10.4 |  |
| [subtract](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9120) | 빼다 | 5.2, 7.3 |  |
| [subtraction](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9120) | 뺄셈 | 2.2, 5.2 |  |
| [successor](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9120) | 바로 뒤의 원소 | 5.1, 5.2, 5.3, 5.4, 10.4 |  |
| [successor function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9120) | 바로 뒤의 원소함수 | 5.2, 5.3 |  |
| [sum](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9150) | 합 | 2.5, 3.2, 5.1, 5.2, 5.3, 6, 6.1, 6.2, 7.1, 8.3, 9.1, 10.1, 10.2, 10.4, 11.2 |  |
| [sum of squares](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9150) | 제곱합 | 3.2 |  |
| [summation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9150) | 합 | 5.2 |  |
| [summation identity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9150) | 합산항등식 | 5.2 |  |
| [sup norm](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9150) | 최소상계노름 | 11.2 |  |
| [support](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9180) | 지지집합, 받침 | 1.1, 2.2, 3.2, 3.5, 4.1, 5.1, 5.2, 6, 6.1, 7.1, 7.2, 8.1, 10.4, 11.1 |  |
| [supremum](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9180) | 상한, 최소상계 | 2.5, 5.3, 8.3, 9.1, 10.2, 10.4 |  |
| [surjective](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9210) | 전사(의) | 3.2, 4.2, 4.3, 11.3 |  |
| [surjective function](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9210) | 전사함수 | 3.2, 4.2 |  |
| [symmetric group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9240) | 대칭군 | 9.1 |  |
| [symmetry](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9240) | 대칭사상, 대칭(성) | 4.3, 8.1 |  |
| tactic |  | 1.2, 2.1, 2.2, 2.3, 2.4, 2.5, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4.1, 4.2, 4.3, 5.1, 5.2, 5.3, 5.4, 6.2, 6.3, 7.1, 7.3, 8.2, 9.1, 9.2, 10.1, 10.2, 10.4, 11.1, 11.2, 12.1 |  |
| [tautology](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9330) | 항진명제, 항상 참인 명제 | 5.3 |  |
| [term](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9360) | 항 | 1.2, 2.1, 2.2, 2.3, 3, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4, 4.1, 4.2, 5.1, 5.2, 5.4, 6.1, 6.3, 7.1, 7.2, 7.3, 9.1, 10.1, 10.2, 11.1, 11.2, 11.3 |  |
| [theorem](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9390) | 정리 | 1.1, 1.2, 2, 2.1, 2.2, 2.3, 2.4, 2.5, 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 4.1, 4.2, 4.3, 5.1, 5.3, 5.4, 6, 6.1, 6.2, 6.3, 7, 7.1, 7.2, 7.3, 9.1, 9.2, 10.2, 10.4, 11.1, 11.2, 11.3, 12.1, 12.2, 13.1, 13.3 |  |
| [top](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9420) | 최고원(소) | 1.2, 6.1, 8.1, 8.2, 9.1, 10.2, 10.4, 11, 11.1, 11.3, 12.2 |  |
| [top element](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9420) | 최고원소 | 9.1, 10.2, 11.1 |  |
| [topological group](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9420) | 위상군 | 11.1 |  |
| [topological space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9420) | 위상공간 | 7.2, 8.2, 11, 11.1, 11.3, 12.2 |  |
| [topology](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9450) | 위상수학, 위상 | 2.5, 7.2, 8.2, 11, 11.1, 11.3, 12.2 |  |
| [total order](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9480) | 전순서 | 2.4, 2.5 |  |
| [trace](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9480) | 대각합, 자취 | 10.4 |  |
| [transform](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9510) | 변환 | 3.3, 4.1 |  |
| [transitive](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9540) | 전이적인, 추이적인 | 2.5, 3.4, 7.2 |  |
| [transitive relation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9540) | 전이적 관계, 추이적 관계 | 3.4 |  |
| [transitivity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9540) | 전이성, 추이성 | 2.4, 3.1 |  |
| [translation](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9540) | 평행이동 | 9.1 |  |
| [transpose](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9570) | 전치행렬, 전치 | 10.4 |  |
| [tree](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9570) | 나무, 수형도 | 6.3 |  |
| [triangle](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9600) | 삼각형 | 2.4, 3.5, 3.6, 6.2, 7.1 |  |
| [triangle inequality](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9600) | 삼각부등식 | 2.4, 3.5, 3.6 |  |
| [trivial filter](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9630) | 자명한 필터 | 11.1 |  |
| [truth value](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9660) | 진리값 | 2.5, 5.3, 6.3 |  |
| [type](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9690) | 유형, 종류 | 1.1, 1.2, 2.1, 2.2, 2.3, 2.4, 2.5, 3.1, 3.6, 4, 4.1, 4.2, 4.3, 5.1, 5.2, 5.3, 5.4, 6.1, 6.2, 6.3, 7.1, 7.2, 7.3, 8.1, 8.2, 8.3, 9.1, 9.2, 10.1, 10.2, 10.4, 11.1, 11.2, 11.3, 12.2, 13.2, 13.3 |  |
| [uncountable](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9720) | 셀 수 없는, 비가산의 | 11.3 |  |
| [unfolding](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9720) | 펼침 | 3.1, 5.4, 7.3, 11.1 |  |
| [uniform boundedness](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9720) | 고른 유계성, 균등유계성 | 12.2 |  |
| [uniform boundedness principle](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9720) | 고른 유계성원리, 균등유계성원리 | 12.2 |  |
| [uniform continuity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9720) | 고른 연속(성), 균등연속(성) | 11.2 |  |
| [uniform space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9750) | 고른공간, 균등공간 | 11, 11.1 |  |
| [uniformity](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9750) | 고름성, 균등성 | 11.2 |  |
| [uniformly bounded](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9750) | 고르게 유계인 | 12.2 |  |
| [uniformly continuous](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9750) | 일양연속, 균등연속 | 11.2 |  |
| [union](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9780) | 합집합 | 2.5, 4.1, 4.2, 4.3, 5.3, 6.1, 6.2, 7.2, 8.3, 9.1, 10.2, 13.2 |  |
| [unique factorization](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9780) | 유일인수분해 | 5.1, 7.3 |  |
| [unique factorization domain](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9780) | 유일인수분해정역 | 7.3 |  |
| [unit](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9780) | 단위, 단원 | 7.3, 9.2, 11.2 |  |
| [unit circle](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9780) | 단위원 | 9.2 |  |
| [unital algebra](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9810) | 단위원(이) 있는 대수 | 9.2 |  |
| [universal quantifier](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9840) | 전칭기호, 보편기호 | 2.3, 2.4, 3.1, 3.2, 7.2, 11.1 |  |
| [universe](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9840) | 모집단 | 10.4 |  |
| [upper bound](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9870) | 상계 | 2.5, 3.1, 3.2, 3.3 |  |
| [usual topology](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9870) | 보통위상 | 7.2 |  |
| [value](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9870) | 값 | 2.4, 2.5, 3.1, 3.2, 3.4, 3.5, 3.6, 4.2, 5.1, 5.2, 5.3, 5.4, 6.3, 7.1, 7.2, 7.3, 8.1, 9.2, 10.3, 10.4, 11, 11.1, 11.2, 12.1, 12.2, 13.3 |  |
| [variable](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9900) | 변수 | 2.1, 3.1, 3.2, 3.6, 4.1, 4.2, 5.2, 5.3, 5.4, 6.3, 7.2, 10.1, 10.4 |  |
| [vector](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9900) | 벡터 | 2.5, 4, 8.1, 8.3, 9.1, 10.1, 10.2, 10.3, 10.4, 12.2 |  |
| [vector space](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9930) | 벡터공간 | 2.5, 4, 8.1, 9.1, 10.1, 10.2, 10.3, 10.4, 12.2 |  |
| [vertex](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=9960) | 꼭지점 | 6.2 |  |
| [weighted average](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=10050) | 가중평균 | 7.1 |  |
| [well defined](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=10050) | 잘 정의된 | 10.4 |  |
| [zero](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=10110) | 영, 영점 | 3.5, 3.6, 4.1, 5.1, 5.2, 5.4, 7.2, 7.3, 8.1, 9.2, 10.2, 10.4, 11.1, 11.2, 12.1, 12.2, 13.3 |  |
| [zero divisor](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=10110) | 영인자 | 3.5, 9.2 |  |
| [zero element](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=10110) | 영원(소) | 4.1, 5.2, 10.2 |  |
| [zero matrix](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=10110) | 영행렬 | 10.4 |  |
| [zero measure](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=10110) | 영측도 | 11.1 |  |
| [zero polynomial](https://www.kms.or.kr/mathdict/list.html?key=&keyword=&sort=ename&start=10110) | 영다항식 | 9.2 |  |
