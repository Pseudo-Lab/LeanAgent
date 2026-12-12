"""Run with lake env python3 verify.py from the pinned mathlib4 checkout."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "Valid82.lean"
MATHLIB = "a3a10db0e9d66acbebf76c5e6a135066525ac900"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

# Share the mathlib import, but discard each declaration after checking its axioms.
ISOLATION = """
set_option Elab.async false
open Lean Elab Command in
elab "#isolated" decl:command audit:command : command => withoutModifyingEnv do
  elabCommand decl
  elabCommand audit
"""


def main():
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if revision != MATHLIB or not version.startswith("Lean (version 4.27.0,"):
        raise SystemExit("Run from the pinned mathlib4 checkout with lake env.")

    text = SOURCE.read_text()
    original = HERE.parent / "problems.jsonl"
    ids = [json.loads(line)["id"] for line in original.read_text().splitlines()]
    matches = list(re.finditer(r"^theorem (\w+)\b", text, flags=re.M))
    if [m[1] for m in matches] != ids or len(ids) != 82 or len(set(ids)) != 82:
        raise SystemExit("Theorem IDs do not match the 82 distinct source IDs.")

    chunks = [text[:matches[0].start()], ISOLATION]
    ends = [m.start() for m in matches[1:]] + [len(text)]
    lines = {}
    for match, end in zip(matches, ends):
        name = match[1]
        lines[name] = text.count("\n", 0, match.start()) + 1
        chunks.extend(("#isolated\n", text[match.start():end], f"\n#print axioms {name}\n"))
    run = subprocess.run(["lean", "-j2", "--json", "--stdin"], input="".join(chunks),
                         text=True, capture_output=True, timeout=600)
    messages = [json.loads(line) for line in run.stdout.splitlines() if line.strip()]
    audits = {}
    for msg in messages:
        if msg["severity"] != "information":
            continue
        match = re.fullmatch(r"'(\w+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                             msg["data"])
        if match and match[1] in lines:
            if match[1] in audits:
                raise SystemExit(f"Duplicate audit for {match[1]}")
            audits[match[1]] = [s.strip() for s in match[2].split(",")] if match[2] else []
    if run.returncode or any(m["severity"] == "error" for m in messages):
        raise SystemExit(run.stderr + "\n".join(m["data"] for m in messages if m["severity"] == "error"))
    if set(audits) != set(ids):
        raise SystemExit("Incomplete axiom audit.")
    items = [{"id": name, "line": lines[name], "axioms": audits[name],
              "passed": set(audits[name]) <= ALLOWED} for name in ids]
    passed = sum(row["passed"] for row in items)
    report = {"lean": version, "mathlib": revision, "allowed_axioms": sorted(ALLOWED),
              "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
              "original_sha256": hashlib.sha256(original.read_bytes()).hexdigest(),
              "exit_code": run.returncode,
              "compiler_warnings": sum(m["severity"] == "warning" for m in messages),
              "total": len(items), "passed": passed, "failed": len(items) - passed, "items": items}
    path = HERE / "verification.json"
    path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(f"{passed}/{len(items)} passed")
    return int(passed != len(items))


if __name__ == "__main__":
    raise SystemExit(main())
