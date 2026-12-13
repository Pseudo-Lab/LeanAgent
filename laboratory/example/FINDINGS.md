# 가정별 판정

| 질문 | 근거 | 검사한 정리 |
| --- | --- | --- |
| 모든 실수에서 성립하는가? | x = ½이면 ¼ < ½이다. | `Boundary.counterexample` |
| x ≥ 1이면 성립하는가? | x ≥ 0이고 x − 1 ≥ 0이므로 곱이 음이 아니다. | `Boundary.include_one` |

[Lean 원본](proofs/Boundary.lean)의 두 선언을 Lean 4.22.0-rc4와 Mathlib v4.22.0-rc4 (`928758ac3743dc7f171fc66f450506723896f1c5`)에서 검사했다. 종료 코드 0, [공리 출력](proofs/Boundary.log)에서 두 선언 모두 `propext`, `Classical.choice`, `Quot.sound`만 사용했다.

같은 버전의 Mathlib가 빌드된 프로젝트에서 `lake env lean <Boundary.lean의 절대 경로>`로 재현한다. 파일을 바꾸면 다시 검사한다.
