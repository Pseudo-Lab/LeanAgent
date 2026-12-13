# LeanAgent v0.1 · 첫 연구와 세션 재개

저장소 루트에서 Claude Code 또는 Codex를 연다. [AGENTS.md](../AGENTS.md)가 공통 진입점이며 [CLAUDE.md](../CLAUDE.md)는 같은 지침을 참조한다. 메인 에이전트 한 명이 [세 계층의 판단](LOOP.md)을 모두 맡는다. Python 도구는 로컬 연구실을 만들고 읽는 일만 한다.

## 예제로 시작하기

첫 세션에서 이렇게 요청한다.

> LeanAgent 부등식 예제를 boundary라는 연구실에 복사해 줘. 처음 질문, 검증한 결론, 남겨 둔 질문을 수학적 이유와 함께 알려 줘. 여기서 멈춰.

새 대화에서 이전 대화를 붙여 넣지 않고 아래 요청을 보낸다.

> boundary 연구를 이어 가자. x ≤ 0인 경우까지 포함해 전체 해집합을 구해 줘. 먼저 수학적으로 설명하고, 원래 두 결과는 보존해 줘. 이번엔 Lean 검증 전에 멈춰.

두 번째 세션은 예제를 다시 복사하지 않는다. 새 범위를 기록하고 0 < x < 1에서 부등식이 실패하는 이유까지 설명해야 한다. **기존 두 정리의 검증과 새 필요충분조건의 검증을 구분**하면 된다.

## 내 문제 시작하기

> 새 연구실 seq에서 수렴하는 실수 수열이 반드시 유계인지 알아보자. 먼저 정의로 증명하는 전략을 검토해 줘. 한 전략만 시도하고 Lean 형식화는 나와 상의하자.

에이전트는 아래 명령에 해당하는 작업을 수행한다. 사용자가 명령을 직접 실행할 필요는 없다. Python 3.11 이상, 추가 패키지 없음.

```sh
python3 laboratory/lab.py demo boundary
python3 laboratory/lab.py new seq --question '수렴하는 실수 수열은 반드시 유계인가?' --goal '정의에 근거한 수학적 설명' --limit '한 전략 검토 후 형식화 전 중단'
python3 laboratory/lab.py list
python3 laboratory/lab.py resume seq
```

연구실은 `laboratory/runs/<이름>/`에 둔다. 기존 이름으로 다시 생성하면 덮어쓰지 않는다. 재개할 때 연구실 이름이 불확실하면 목록을 확인하고 후보가 여럿이면 연구자에게 묻는다. 개인 기록은 Git에서 기본 제외한다. 로컬 파일이므로 다른 기기나 워크트리에 자동 동기화되지 않는다.

`--limit`은 에이전트가 따를 중단 조건이다. 프로세스의 시간이나 비용을 강제하는 장치는 없다. 지침에서 맡긴 범위를 벗어난 자동 실행이나 서브 에이전트 호출은 이 버전에 포함하지 않는다.

## 부등식 예제 재검증

[공개 예제](example/STATE.md)는 두 결과를 이미 검사했다. 기록을 읽는 데는 Lean이 필요 없다. 재실행할 때는 Lean과 Mathlib v4.22.0-rc4가 준비된 프로젝트를 사용한다. 저장소 루트에서 아래 경로를 본인의 프로젝트로 지정한다.

```sh
proof="$PWD/laboratory/example/proofs/Boundary.lean"
mathlib=/path/to/mathlib4
(cd "$mathlib" && lake env lean "$proof")
```

종료 코드가 0인지 확인하고 두 선언의 출력을 [기록한 공리 목록](example/proofs/Boundary.log)과 대조한다. 새 증명은 개인 연구실의 `proofs/`에 작성한다. Mathlib 환경이 없으면 수학적 설명을 먼저 공유하고 새 증명은 미검증으로 남긴다.
