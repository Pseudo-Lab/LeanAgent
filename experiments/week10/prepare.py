"""Prepare the frozen Week 10 repair cases under metrics/ using pinned Lean projects."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
METRICS = HERE.parents[1] / "metrics/week10"
REPAIR_EXPERIMENTS = ("one-shot-pilot", "one-shot-142")


def read_jsonl(path):
    with path.open(encoding="utf-8") as stream:
        return [json.loads(line) for line in stream]


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def read_text(path):
    return path.read_text(encoding="utf-8")


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def command(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def project(pin, checkouts, build):
    version = pin["toolchain"].split(":")[1]
    path = checkouts / version / pin["checkout"]
    if build and not path.exists():
        path.mkdir(parents=True)
        subprocess.run(["git", "init", "--quiet"], cwd=path, check=True)
    if not path.is_dir():
        raise ValueError(f"Missing pinned checkout: {path}. Use --build or supply a prepared --checkouts directory.")
    if build and subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=path,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
        if not command(["git", "remote"], path):
            subprocess.run(["git", "remote", "add", "origin", pin["url"]], cwd=path, check=True)
        subprocess.run(["git", "fetch", "--depth", "1", "origin", pin["revision"]], cwd=path, check=True)
        subprocess.run(["git", "checkout", "--detach", "FETCH_HEAD"], cwd=path, check=True)
    if command(["git", "rev-parse", "HEAD"], path) != pin["revision"]:
        raise ValueError(f"Pinned revision mismatch in {path}")
    if read_text(path / "lean-toolchain").strip() != pin["toolchain"]:
        raise ValueError(f"Toolchain mismatch in {path}")
    if build:
        has_mathlib = pin["url"].endswith("/mathlib4")
        manifest = path / "lake-manifest.json"
        if manifest.is_file():
            deps = json.loads(read_text(manifest))["packages"]
            has_mathlib |= any(dep.get("name") == "mathlib" for dep in deps)
        if has_mathlib:
            subprocess.run(["lake", "exe", "cache", "get"], cwd=path, check=True)
        if not pin["url"].endswith("/mathlib4"):
            subprocess.run(["lake", "build"], cwd=path, check=True)
    lean = command(["lake", "env", "which", "lean"], path)
    if "version " + version.removeprefix("v") not in command([lean, "--version"], path):
        raise ValueError(f"Wrong Lean compiler in {path}")
    lean_path = command(["lake", "env", "printenv", "LEAN_PATH"], path)
    return {"cwd": str(path), "lean_argv": [lean, "--stdin", "--json"], "env": {"LEAN_PATH": lean_path}}


def verify_prefix(case, record, original, checkout):
    offset = record["source_offset"]
    if offset is not None:
        source = read_text(checkout / original["file_path"])
        if not source[offset:].startswith(original["src"]):
            raise ValueError(f"Source excerpt mismatch for {case['id']}")
        prefix_options = (source[:offset] + case["prefix"],)
    else:
        prefix_options = (original["header"] + separator + case["prefix"] for separator in ("", "\n\n"))
    for prefix in prefix_options:
        if digest(prefix) == record["prefix_sha256"]:
            return prefix
    raise ValueError(f"Source context hash mismatch for {case['id']}")


def run_control(case, source, expected_success):
    result = subprocess.run(case["lean_argv"], cwd=case["cwd"], env=os.environ | case["env"],
                            input=source, text=True, capture_output=True, timeout=300)
    messages = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    errors = [msg["data"] for msg in messages if msg["severity"] == "error"]
    if expected_success:
        label = "'" + case["audit_name"] + "'"
        audits = [msg["data"] for msg in messages
                  if msg["severity"] == "information" and msg["data"].startswith(label)]
        allowed = set(case["allowed_axioms"])
        axiom_start = label + " depends on axioms: ["
        valid = len(audits) == 1 and (
            audits[0] == label + " does not depend on any axioms" or
            (audits[0].startswith(axiom_start) and audits[0].endswith("]") and
             {name.strip() for name in audits[0][len(axiom_start):-1].split(",")} <= allowed)
        )
        if result.returncode or errors or not valid:
            raise ValueError(f"Clean control failed for {case['id']}: {errors or audits or result.stderr}")
    elif not result.returncode or errors != case["diagnostics"]:
        raise ValueError(f"Draft diagnostics changed for {case['id']}: {errors or result.stderr}")
    return {"returncode": result.returncode, "stdout": result.stdout, "stderr": result.stderr}


def prepare(record, original, environment, root):
    case = record["case"] | environment
    case["verify_prefix"] = verify_prefix(case, record, original, Path(environment["cwd"]))
    proof = original["src"].removeprefix(case["prefix"])
    clean = case["verify_prefix"] + proof + case["verify_suffix"]
    if digest(clean) != record["clean_sha256"]:
        raise ValueError(f"Clean declaration hash mismatch for {case['id']}")
    draft = case["verify_prefix"] + case["draft"] + case["verify_suffix"]
    clean_result = run_control(case, clean, expected_success=True)
    draft_result = run_control(case, draft, expected_success=False)
    key = record["key"]
    folder = root / "cases" / key
    folder.mkdir(parents=True, exist_ok=True)
    for stage, content, result in (("clean", clean, clean_result), ("draft", draft, draft_result),
                                   ("restored", clean, clean_result)):
        (folder / f"{stage}.lean").write_text(content, encoding="utf-8")
        write_json(folder / f"{stage}.result.json", result)
    temporary = folder / "case.json.tmp"
    write_json(temporary, case)
    if "sketch" in record:
        (root / "nl").mkdir(exist_ok=True)
        write_json(root / "nl" / f"{key}.json", record["sketch"] | {
            "case_key": key, "id": case["id"], "case_sha256": digest(read_text(temporary)),
        })
    temporary.replace(folder / "case.json")
    print(f"{record['experiment']}: {key}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("experiment", choices=REPAIR_EXPERIMENTS)
    parser.add_argument("--checkouts", type=Path, default=METRICS / "checkouts")
    parser.add_argument("--build", action="store_true", help="Fetch missing revisions and build Lean projects.")
    parser.add_argument("--case", action="append", help="Prepare only the named case key. May be repeated.")
    args = parser.parse_args()
    root = METRICS / args.experiment
    rows = read_jsonl(DATA / "repair-cases.jsonl")
    records = [row for row in rows if row["experiment"] == args.experiment]
    if args.case:
        keys = set(args.case)
        records = [row for row in records if row["key"] in keys]
        if keys != {row["key"] for row in records}:
            parser.error("Unknown case key for the chosen experiment")
    library = json.loads(read_text(DATA / "environments.json"))
    corpus = {row["id"]: row for row in read_jsonl(DATA / "combined-142/problems.jsonl")}
    if (root / "trials").exists():
        parser.error(f"{root}/trials already exists. Move the run directory before preparing new cases.")
    checkouts = args.checkouts.resolve()
    projects = {}
    for record in records:
        name = record["environment"]
        if name not in projects:
            projects[name] = project(library[name], checkouts, args.build)
        prepare(record, corpus[record["case"]["id"]], projects[name], root)


if __name__ == "__main__":
    main()
