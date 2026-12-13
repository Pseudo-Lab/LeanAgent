"""Exercise handoff across processes without touching local research."""

from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


class LabTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        source = Path(__file__).parent
        shutil.copy(source / "lab.py", self.root)
        shutil.copytree(source / "example", self.root / "example")

    def lab(self, *args, success=True):
        result = subprocess.run(
            [sys.executable, "lab.py", *args],
            cwd=self.root,
            capture_output=True,
            text=True,
        )
        self.assertEqual(result.returncode, 0 if success else 2, result.stderr)
        return result.stdout

    def test_resume_latest_state(self):
        self.lab("new", "수열", "--question", "수렴하면 유계인가?", "--goal", "증명")
        state = self.root / "runs/수열/STATE.md"
        state.write_text("다음 단계는 유한한 앞부분의 상계 찾기", encoding="utf-8")
        self.lab("demo", "수열", success=False)
        self.lab(
            "new", "수열", "--question", "다른 질문", "--goal", "증명", success=False
        )
        output = self.lab("resume", "수열")
        self.assertIn("앞부분", output)
        self.assertIn("수렴하면 유계인가?", output)
        self.assertEqual(self.lab("list").strip(), "수열")

    def test_example_is_independent(self):
        self.lab("demo")
        folder = self.root / "runs/boundary"
        self.assertTrue((folder / "proofs/Boundary.lean").is_file())
        self.assertIn("최초 과제 완료", self.lab("resume", "boundary"))
        (folder / "STATE.md").write_text("개인 메모", encoding="utf-8")
        self.assertNotIn("개인 메모", self.lab("demo", "another"))

    def test_invalid_paths(self):
        for arg in ("..", "../outside", "/tmp", "a/b"):
            self.lab("demo", arg, success=False)
        self.lab("resume", "missing", success=False)
        self.assertFalse((self.root / "runs").exists())
