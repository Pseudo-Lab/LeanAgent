# Week 10 초기 하네스

같은 Lean 명제와 오류가 있는 증명을 두 조건에 준다. 두 조건 모두 한 번만 수정하고 같은 검증기에 제출한다. A(`blind`)는 원본만 보고, B(`feedback`)는 원본과 Lean 오류 메시지를 본다. 이 비교로 측정하려는 것은 **수정할 때 진단을 읽을 수 있는 효과**다.

## 실험과 재현

| 실험 | 당시 결과 | 고정 기록 |
| --- | --- | --- |
| 16문제 단회 수리 파일럿 | 진단 제공 시 60/96에서 72/96으로 상승 | [보고서](oneshot/REPORT.ko.md) · [문항별 판정](results/one-shot-pilot.jsonl) |
| 142문제 단회 수리 확장 | 1,702쌍에서 Lean 진단 추가 +5.99%p, 오류가 있는 영어 풀이 추가 +1.18%p | [보고서](full142/REPORT.ko.md) · [문항별 판정](results/one-shot-142.jsonl) |
| 30문제 오류 진단 | Lean 81/90, 영어 78/90. 표현 대응이 애매한 3문제 제외 후 73/81, 72/81 | [보고서](diagnosis30/REPORT.ko.md) · [응답과 판정](results/diagnosis30.jsonl) |

### 기존 결과 확인

저장소 루트에서 Python 3.11 이상으로 실행한다. 원래 프롬프트의 SHA-256과 계획한 조합 전체를 확인하고, 기록된 판정으로 대응 비교를 다시 계산한다. 단회 수리 기록에는 원래 응답과 채점 대상 소스의 해시가 있다. 30문제의 수동 채점을 확인할 수 있도록 구조화된 응답과 세 항목별 판정 근거를 같이 담았다.

```sh
python3 experiments/week10/check_results.py
```

### 환경과 새 모델 실행

원 실험은 Codex CLI 0.172.0에서 Luna·Sol·Astra를 `medium`으로 조건당 한 번씩 호출했다. 새 실행에는 해당 모델을 호출할 수 있는 Codex CLI 계정이 필요하다. 응답과 통과율은 새 실행에서 달라질 수 있다.

단회 수리에는 Elan과 Git이 필요하다. [환경 목록](data/environments.json)에 Lean 도구 체인과 소스 커밋 10개를 고정했다. `--build`는 지정된 프로젝트를 `metrics/week10/checkouts/`에 가져와 준비한다. 이미 빌드한 체크아웃이 있으면 `--checkouts <디렉터리>`로 넘길 수 있다. 하위 경로는 환경 목록의 `<Lean 버전>/<checkout>`이다. 준비 단계는 원래 선언 문맥과 정상본 해시를 확인한 뒤 실제 Lean으로 정상본·손상본을 검사한다. 복원본은 해시가 같은 정상본 판정을 공유한다.

실행 전에 준비 명령에 `--case mini-mathd-algebra-48`을 추가하면 문항 하나로 Lean 검증 환경을 확인할 수 있다. 전체 모델 러너를 시작하기 전에는 `--case` 없이 해당 실험의 모든 문항을 준비한다.

```sh
python3 experiments/week10/prepare.py one-shot-pilot --build
python3 experiments/week10/oneshot/run.py

python3 experiments/week10/prepare.py one-shot-142 --build
python3 experiments/week10/full142/matrix.py
python3 experiments/week10/full142/grading.py
python3 experiments/week10/full142/review_errors.py
python3 experiments/week10/full142/verify.py --complete
python3 experiments/week10/full142/summarize.py

python3 experiments/week10/diagnosis30/run.py run
```

142문제 재실행은 고정된 142개 입력만 사용한다. F009는 오류 주입을 바로잡은 버전, F018은 원래 프롬프트와 감사 이름을 바로잡은 검증 문맥을 쓴다. 후보 가드와 Lean 검사에는 원 실험과 같이 단계별 180초 상한을 적용한다. 새 실행은 후보를 직렬 검사하므로 원 실험의 배치 채점과 실행 시간은 달라질 수 있다.

30문제의 새 응답은 [블라인드 채점 지침](diagnosis30/grading-notes.md)에 따라 검토한다. `metrics/week10/diagnosis30/blind/`의 각 패킷에 대해 동일 파일명으로 `grades/` 아래 JSON을 저장한다. 키는 `blind_id`, `location`, `diagnosis`, `repair`, `justification`이고, 가운데 세 값은 불리언이다. `python3 experiments/week10/diagnosis30/run.py report`로 전체 판정을 확인하고 집계한다.

빌드, 실행 로그, 새 결과는 `metrics/week10/` 아래에 생성된다.

## 동작 확인

저장소 루트에서 Python 3.11 이상과 Elan으로 실행한다. 기본 예제는 Lean 4.36.0과 표준 라이브러리를 사용한다. Week 4의 자연수 예제와 [검증기](<../../docs/research/verification-repair/손지연/experiment(week4)/evidence/implementation/verification-repair/README.md>)를 재사용한다.

```sh
python3 experiments/week10/harness.py
```

예제는 `(n : Nat) : n + 0 = n`의 잘못된 초안을 검사한 뒤 양쪽에 저장된 `by rfl`을 제출한다. 실제 Lean이 두 후보를 모두 승인하면 연결 점검이 끝난다. 이때 모델 호출은 0회다.

## 모델 연결

`--agent` 뒤에 로컬 프로그램과 인자를 둔다. 하네스가 조건마다 같은 명령을 새 작업 디렉터리에서 한 번씩 실행한다. 프로그램은 표준 입력에서 JSON 하나를 읽고 표준 출력에 `by`로 시작하는 증명 본문만 쓴다. 실행 파일이나 스크립트 경로는 절대 경로 또는 PATH에서 찾을 수 있는 이름을 쓴다. 아래는 연결 규약을 확인하는 고정 응답 예제다.

```sh
python3 experiments/week10/harness.py --agent python3 -c 'import json, sys; json.load(sys.stdin); print("by rfl")'
```

입력의 `prefix`, `draft`, `suffix`, `instruction`은 두 조건에서 같다. `lean_diagnostics`만 A에서는 `null`, B에서는 오류 메시지 목록이다. 실제 모델 실험에서는 한 요청만 읽는 어댑터를 사용하고 모델 버전, 샘플링 설정과 출력 토큰 한도를 두 조건에 동일하게 적용한다. 작업 디렉터리는 분리되지만 프로세스에는 로컬 사용자 권한이 있다. 대화 이력이나 로컬 파일을 검색하는 에이전트는 이 비교 조건을 지키도록 별도로 설정해야 한다.

다른 문제에는 기존 검증기의 `init`으로 등록한 오류 증명 task JSON을 `--task <경로>`로 지정한다. `--task`와 `--out`은 `--agent` 앞에 둔다.

## 결과 읽기

실행 시 출력한 `metrics/week10/<실행 ID>/`에서 확인한다. `--out`으로 새 결과 경로를 지정할 수도 있다.

- `initial/verification.json`에는 공통 초안의 실제 Lean 오류가 남는다.
- `blind/`, `feedback/`에는 입력, 제출한 후보, 최종 판정과 검증 로그가 남는다. 최종 판정에는 원래 명제 보존과 전이적 공리 검사가 포함된다.
- `summary.json`에는 실행 모드, 문제·환경 고정값, 조건별 통과 여부, 호출 횟수와 소요 시간이 남는다. `verified: null`은 실행 환경이나 어댑터 문제로 평가를 마치지 못했다는 뜻이다. 양쪽 평가가 끝나면 증명이 틀린 조건이 있어도 하네스는 종료 코드 0을 반환한다.
- `lean_ms`는 제출한 후보의 주 검사 시간이고 `elapsed_ms`는 조건별 준비와 계측을 포함한다. 공통 초안 검사 시간은 `initial/trace.jsonl`에 있다. 내장 호출 횟수는 어댑터 실행 횟수이며, API 토큰·요금은 별도로 수집해야 한다.

이 예제는 하네스의 동작을 확인하는 용도다. 모델 성능을 비교하려면 문제와 반복 횟수, 실행 순서 및 비용 기준을 별도로 정한다.
