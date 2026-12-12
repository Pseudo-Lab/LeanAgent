# Week 10 실험용 Lean 4 문제 142개

[problems.jsonl](problems.jsonl)은 한 줄에 한 문제를 담는다. 앞 82줄은 miniF2F v1 개발 세트에서 원본 증명이 있어 Lean 4로 이식한 문제이고, 뒤 60줄은 Refactor Arena Final의 원래 순서(F001–F060)다.

| 데이터 | 출처 | 문항 수 |
| --- | --- | ---: |
| miniF2F | v1 valid | 82 |
| Refactor Arena Final | Strata · PhysLib · CSLib · ArkLib · LeanPool · PutnamBench | 각 10 |
| 합계 | | 142 |

각 행의 `id`는 고유 식별자, `statement`는 Lean 4 명제, `src`는 참조 증명을 포함한 전체 선언이다. 증명 생성 실험에서는 `src`를 정답으로 따로 보관한다. Arena 리팩터링 실험에서는 같은 필드를 초기 증명으로 사용할 수 있다.

- **miniF2F**의 선언은 [검증된 Lean 4 파일](../minif2f-v1-valid/lean4/Valid82.lean)에서 추출했다. 기존 [검증 기록](../minif2f-v1-valid/lean4/verification.json)은 Lean 4.27.0에서 82/82 통과다. 각 행의 URL은 Lean 3 원문을, 버전의 커밋은 mathlib를 가리킨다. [원본 라이선스](../minif2f-v1-valid/LICENSE)
- **Arena**는 Final 스냅샷인 `benchmark_data_final.jsonl`의 60행에 식별자와 데이터셋 이름을 추가했다. 원본 SHA-256은 `d53690b057f9972f44643678ee6b5eee7a66f56e1a7d2678a2e5ff47fadbd682`다. 재검증할 때는 각 행의 `url`, `version_info`, `file_path`가 지정한 저장소·리비전·파일의 선언 문맥을 사용한다.
- 이번 통합에서는 행 수, ID 고유성, 명제와 참조 선언의 대응을 검사했다. 142개 전체를 다시 컴파일하지는 않았다.

## 소스 라이선스

Arena에서 발췌한 선언과 변형에는 해당 원본의 라이선스가 적용된다. 저장소와 고정 커밋은 [환경 목록](../environments.json)에 있다. PutnamBench 문항의 원본 버전은 각 행에 기록되어 있으며 Lean 검증 환경은 고정 Mathlib를 사용한다.

- ArkLib · [ArkLib-LICENSE](licenses/ArkLib-LICENSE)
- Strata · [Strata-LICENSE-APACHE](licenses/Strata-LICENSE-APACHE)
- Strata · [Strata-LICENSE-MIT](licenses/Strata-LICENSE-MIT)
- cslib · [cslib-LICENSE](licenses/cslib-LICENSE)
- lean-pool · [lean-pool-LICENSE](licenses/lean-pool-LICENSE)
- mathlib4 · [mathlib4-LICENSE](licenses/mathlib4-LICENSE)
- physlib · [physlib-LICENSE](licenses/physlib-LICENSE)
- miniF2F · [원본 라이선스](../minif2f-v1-valid/LICENSE)
