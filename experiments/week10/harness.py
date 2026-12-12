"""One paired proof-repair trial using the repository's Lean verifier."""
import argparse
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from uuid import uuid4

ROOT = Path(__file__).resolve().parents[2]
BACKEND = (ROOT / "docs/research/verification-repair/손지연/experiment(week4)"
           / "evidence/implementation/verification-repair")
sys.path.insert(0, str(BACKEND))
from lean_repair.contracts import TaskSpec, digest, write_json
from lean_repair.lean import LeanVerifier
from lean_repair.runtime import ProcessRunner, Trace


def smoke_task(directory):
    """Pin a copy of the Week 4 example to the locally tested Lean release."""
    examples = BACKEND / "examples"
    project = directory / "project"
    project.mkdir(parents=True)
    for name in ("lakefile.toml", "lake-manifest.json"):
        shutil.copyfile(examples / "project" / name, project / name)
    toolchain = "leanprover/lean4:v4.36.0"
    (project / "lean-toolchain").write_text(toolchain + "\n")
    config = json.loads((examples / "nat.json").read_text())
    config["pins"]["toolchain"] = toolchain
    for name in ("source", "reference"):
        shutil.copyfile(examples / config[name], directory / config[name])
    path = directory / "task.json"
    write_json(path, config)
    return path


def run_arm(task, root, name, request, command):
    trace = Trace(root / name)
    directory = trace.directory
    runner = ProcessRunner(trace, task.limits["task_seconds"])
    verifier = LeanVerifier(task, runner)
    row = {"condition": name, "verified": None, "agent_calls": 0}
    started = monotonic()
    try:
        write_json(directory / "request.json", request)
        prepared = verifier.prepare()
        if prepared.status != "candidate_pass":
            row.update(status=prepared.status, detail=prepared.detail)
            return row

        if command:
            row["agent_calls"] = 1
            with TemporaryDirectory(prefix="leanagent-") as workdir:
                call = runner.run(command, workdir, directory / "agent",
                                  task.limits["model_seconds"], json.dumps(request, ensure_ascii=False))
            row["agent_ms"] = call["elapsed_ms"]
            if call["returncode"] != 0 or call["timeout"] or call["wall_time_limit"]:
                row.update(status="agent_error", detail="see agent/process.json")
                return row
            proof = Path(call["stdout"]).read_text().strip()
        else:
            proof = (BACKEND / "examples/nat_body.txt").read_text().strip()
        (directory / "candidate.txt").write_text(proof + "\n")
        result = verifier.verify(proof, "submission", "final")
        write_json(directory / "verification.json", result.to_dict())
        row.update(status=result.status, lean_ms=result.elapsed_ms, metrics=result.metrics)
        if result.status == "verified":
            row["verified"] = True
        elif result.status in {"incomplete", "proof_error", "invalid_candidate", "resource_limit"}:
            row["verified"] = False
        return row
    finally:
        row["elapsed_ms"] = round((monotonic() - started) * 1000)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--task", type=Path, help="registered Week 4 Lean task JSON")
    parser.add_argument("--out", type=Path, help="new directory for this run")
    parser.add_argument("--agent", nargs=argparse.REMAINDER, metavar="COMMAND",
                        help="stateless command and args, placed last; reads JSON, writes a by proof")
    args = parser.parse_args()
    if args.agent == [] or (args.task and not args.agent):
        parser.error("provide an agent command for a custom task")
    out = (args.out or ROOT / "metrics/week10" / uuid4().hex).resolve()
    try:
        out.mkdir(parents=True, exist_ok=False)
    except FileExistsError:
        parser.error(f"output already exists: {out}")
    print(out, flush=True)
    summary = {"mode": "external" if args.agent else "smoke", "command": args.agent,
               "status": "incomplete", "arms": []}
    try:
        path = args.task.resolve() if args.task else smoke_task(out / "example")
        task = TaskSpec.load(path)
        summary.update(task=task.task_id, task_config=str(path),
                       config_sha256=digest(path.read_bytes()), pins=task.config["pins"],
                       limits=task.limits, submissions_per_arm=1)
        trace = Trace(out / "initial")
        verifier = LeanVerifier(task, ProcessRunner(trace, task.limits["setup_seconds"]))
        prepared = verifier.prepare()
        if prepared.status != "candidate_pass":
            raise ValueError(f"setup: {prepared.status}, {prepared.detail}")
        initial = verifier.verify(task.initial_body, "initial")
        write_json(trace.directory / "verification.json", initial.to_dict())
        if initial.status not in {"proof_error", "incomplete"}:
            raise ValueError(f"expected a repairable draft, got {initial.status}")
        common = {"instruction": "Return only a complete Lean by proof for the marked body.",
                  "prefix": task.text[:task.body_start], "draft": task.initial_body,
                  "suffix": task.text[task.body_end:]}
        errors = [item["message"] for item in initial.diagnostics if item["severity"] == "error"]
        if not errors:
            raise ValueError("initial proof failed without a Lean error message")
        for name, feedback in (("blind", None), ("feedback", errors)):
            request = {**common, "lean_diagnostics": feedback}
            row = run_arm(task, out, name, request, args.agent)
            summary["arms"].append(row)
            write_json(out / "summary.json", summary)
        summary["status"] = ("completed" if all(row["verified"] is not None for row in summary["arms"])
                             else "incomplete")
    except (ValueError, OSError, KeyError) as exc:
        summary["error"] = str(exc)
    finally:
        write_json(out / "summary.json", summary)
    print(json.dumps(summary["arms"], ensure_ascii=False))
    if "error" in summary:
        print(summary["error"], file=sys.stderr)
    return 0 if summary["status"] == "completed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
