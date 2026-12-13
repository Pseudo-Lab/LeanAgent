"""Local notebook setup and handoff for a single LeanAgent session."""

import argparse
import re
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUNS = HERE / "runs"


def name(value):
    if not re.fullmatch(r"[\w-]+", value) or value.startswith("-"):
        raise argparse.ArgumentTypeError(
            "이름에는 문자, 숫자, 밑줄, 하이픈을 사용하세요."
        )
    return value


def nonempty(value):
    if not value.strip():
        raise argparse.ArgumentTypeError("빈 값을 사용할 수 없습니다.")
    return value.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    new = commands.add_parser("new", help="새 연구 시작")
    new.add_argument("name", type=name)
    new.add_argument("--question", type=nonempty, required=True)
    new.add_argument("--goal", type=nonempty, required=True)
    new.add_argument(
        "--limit", type=nonempty, default="가설 하나를 검토한 뒤 결과 공유"
    )
    demo = commands.add_parser("demo", help="부등식 예제 복사")
    demo.add_argument("name", type=name, nargs="?", default="boundary")
    resume = commands.add_parser("resume", help="현재 상태와 연구 목표 읽기")
    resume.add_argument("name", type=name)
    commands.add_parser("list", help="로컬 연구실 목록")
    args = parser.parse_args()

    if RUNS.is_symlink():
        parser.error("runs에는 일반 디렉터리를 사용하세요.")
    if args.action == "list":
        for folder in sorted(RUNS.glob("*")):
            if not folder.is_symlink() and (folder / "CHARTER.md").is_file():
                print(folder.name)
        return

    folder = RUNS / args.name
    if folder.is_symlink():
        parser.error("연구실 경로가 심볼릭 링크입니다.")
    try:
        if args.action == "demo":
            shutil.copytree(HERE / "example", folder)
        elif args.action == "new":
            folder.mkdir(parents=True)
            charter = (
                f"# {args.name}\n\n## 최초 질문\n\n{args.question}\n\n"
                f"## 성공 조건\n\n{args.goal}\n\n## 중단 조건\n\n{args.limit}\n"
            )
            (folder / "CHARTER.md").write_text(charter, encoding="utf-8")
            (folder / "STATE.md").write_text(
                "# 시작 전\n\n[연구 질문](CHARTER.md)을 확인하고 첫 가설을 고른다.\n",
                encoding="utf-8",
            )
            (folder / "proofs").mkdir()
            (folder / "experiments").mkdir()

        print(folder.relative_to(HERE.parent))
        for filename in ("STATE.md", "CHARTER.md"):
            print((folder / filename).read_text(encoding="utf-8"))
    except FileExistsError:
        parser.error(f"이미 있는 연구실입니다. resume {args.name} 으로 이어 가세요.")
    except FileNotFoundError as exc:
        parser.error(f"연구실 또는 필수 파일을 찾지 못했습니다. {exc.filename}")


if __name__ == "__main__":
    main()
