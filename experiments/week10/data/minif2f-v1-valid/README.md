# miniF2F v1 개발 세트의 명제와 증명 82개

[problems.jsonl](problems.jsonl)에 원본 Lean 3 개발 세트의 순서대로 한 줄에 한 문항을 저장했다. 원본 `valid.lean`의 정리 244개 중 증명 본문에 `sorry`, `admit`, `sorryAx`가 독립된 식별자로 등장하는 162개를 제외했다. 난이도는 추출 조건에 사용하지 않았다.

각 행의 `id`는 원본 정리명이다. `statement`는 `theorem`부터 마지막 `:=`까지이며, `proof`는 `begin`부터 `end`까지다. 두 필드를 줄바꿈 하나로 이으면 원본 선언을 재구성할 수 있다. `start_line`, `end_line`은 원본의 1부터 시작하는 양끝 포함 줄 번호이며, `source_url`은 해당 줄의 고정 링크다.

출처는 [OpenAI miniF2F의 v1 리비전](https://github.com/openai/miniF2F/blob/f0dcc8b59e630fba00ba9569ca6714700e0a8801/lean/src/valid.lean)이다. 원본 파일의 SHA-256은 `1eb70f26cd889be75fab1dcb080115be5e7302670c2bbc5b828c420a673fc273`이다. 각 선언은 원본의 공통 import와 locale 설정을 전제로 한다.

원본 표기: Copyright (c) 2021 OpenAI. All rights reserved. Authors: Kunhao Zheng, Stanislas Polu, David Renshaw, OpenAI GPT-f. 이 발췌에는 원본 Lean 자료의 [Apache License 2.0](LICENSE)이 적용된다.

## Lean 4 이식 및 검증

2026-12-06에 원본 순서대로 82개를 이식했다. [Lean 4 선언·증명](lean4/Valid82.lean)과 [문항별 공리 검사 결과](lean4/verification.json)는 같은 정리명으로 대응한다. v1의 변수 타입·가정·결론을 기준으로 Lean 4 표기와 라이브러리 이름을 옮겼고, 필요한 경우 같은 목표에 대해 증명을 새로 작성했다. 예를 들어 `mathd_numbertheory_301`은 양의 자연수 `j : ℕ+`를 유지하고 나머지 연산에 쓰이는 강제 변환의 도착 타입 `(j : ℕ)`을 명시했다.

사용 환경은 Lean 4.27.0과 [mathlib 커밋 a3a10db](https://github.com/leanprover-community/mathlib4/tree/a3a10db0e9d66acbebf76c5e6a135066525ac900)이다. 이 버전은 [Google DeepMind의 Lean 4판](https://github.com/google-deepmind/miniF2F/blob/f0a20e14c1eeccd859d51bb4c2b3ee487889c303/lake-manifest.json)과 같은 mathlib 리비전을 사용한다. 초기 하네스의 Lean 4.36.0 기본 예제와는 환경이 다르다.

검증기는 원본과 정리명·순서가 일치하는지 확인한다. 이어서 mathlib을 로드하고 각 선언을 Lean으로 검사한 다음, `#print axioms`로 전이적 공리 목록을 읽고 해당 선언을 환경에서 제거한다. 따라서 앞 문항의 증명을 다음 문항이 사용할 수 없다. 컴파일 오류가 없고, 각 정리의 공리가 `propext`, `Classical.choice`, `Quot.sound` 범위에 있을 때 통과로 센다. 위 mathlib 커밋과 빌드 캐시를 준비한 체크아웃의 루트에서 다음 명령으로 재현할 수 있다.

```sh
lake env python3 /path/to/lean4/verify.py
```

**문항 해석에 주의할 사례.** `mathd_algebra_462`는 v1 원문에 분수의 수 체계가 명시되지 않았다. 이식본은 그 표기를 유지해 Lean 4가 자연수 나눗셈으로 해석한다. 이때는 양변이 모두 0이다. 유리수 분수 계산 능력을 평가한다면 [유리수 타입을 명시한 공개 포트](https://github.com/yangky11/miniF2F-lean4/blob/5746b7d6c47855ce1294bed87329618ff7f1bc31/MiniF2F/Valid/mathd_algebra_462.lean)의 명제와 구분해야 한다. 유리수로 명시한 식도 별도로 `norm_num`으로 확인했으며 82개 집계에는 원문 표기 한 건만 포함했다.
