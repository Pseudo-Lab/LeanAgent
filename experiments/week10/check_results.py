"""Verify archived prompt hashes and recompute the Week 10 paired outcomes offline."""

from collections import Counter
from itertools import product

from diagnosis30 import run as diagnosis
from full142 import matrix
from oneshot import run as pilot
from prepare import DATA, HERE, digest, read_jsonl


SCORED = {"passed", "lean_error", "lean_syntax_error", "proof_policy", "axiom_policy", "invalid_response"}


def paired(pairs):
    outcomes = Counter(pairs)
    gain = outcomes[False, True]
    loss = outcomes[True, False]
    before = loss + outcomes[True, True]
    after = gain + outcomes[True, True]
    total = sum(outcomes.values())
    return total, before, after, gain, loss


def show(label, values):
    n, before, after, gain, loss = values
    print(f"{label}: {before}/{n} -> {after}/{n}; {(after - before) / n:+.2%}; gains {gain}, losses {loss}")


def repair_results(experiment, cases):
    arms = ("formal", "sketch") if experiment == "one-shot-142" else ("formal",)
    observed = {}
    for row in read_jsonl(HERE / "results" / (experiment + ".jsonl")):
        key, model, condition, arm = (row[k] for k in ("case", "requested_model", "condition", "presentation"))
        identity = key, model, condition, arm
        record = cases[key]
        prompt = matrix.prompt(record["case"], condition)
        if experiment == "one-shot-pilot" and prompt != pilot.prompt(record["case"], condition):
            raise ValueError(f"Pilot prompt differs for {identity}")
        if arm == "sketch":
            prompt += "\n\nProof sketch:\n" + record["sketch"]["text"]
        if digest(prompt) != row["prompt_sha256"] or identity in observed:
            raise ValueError(f"Prompt hash mismatch or duplicate: {identity}")
        observed[identity] = row["status"]
    if set(observed) != set(product(cases, matrix.MODELS, matrix.CONDITIONS, arms)):
        raise ValueError(f"{experiment} does not contain the complete set of planned trials")

    def compare(keys):
        return paired((observed[left] == "passed", observed[right] == "passed")
                      for left, right in keys if observed[left] in SCORED and observed[right] in SCORED)

    diag = compare(((key, model, blind, arm), (key, model, informed, arm))
                   for key, model, arm, (blind, informed) in
                   product(cases, matrix.MODELS, arms, (("S1", "S3"), ("S2", "S4"))))
    show(f"{experiment} / Lean diagnostics", diag)
    if experiment == "one-shot-142":
        sketch = compare(((key, model, condition, "formal"), (key, model, condition, "sketch"))
                         for key, model, condition in product(cases, matrix.MODELS, matrix.CONDITIONS))
        show(f"{experiment} / English sketch", sketch)
        if sketch != (1702, 1110, 1130, 136, 116):
            raise ValueError(f"Unexpected English sketch counts: {sketch}")
    return diag


def diagnosis_results():
    cases = diagnosis.cases()
    observed = {}
    for row in read_jsonl(HERE / "results/diagnosis30.jsonl"):
        key, model, arm = (row[k] for k in ("case", "model", "arm"))
        identity = key, model, arm
        case, _ = cases[key]
        if diagnosis.digest(diagnosis.prompt(case, arm)) != row["prompt_sha256"] or identity in observed:
            raise ValueError(f"Prompt hash mismatch or duplicate: {identity}")
        grade = row["grade"]
        observed[identity] = all(grade[dimension] for dimension in ("location", "diagnosis", "repair"))
    if set(observed) != set(product(cases, diagnosis.MODELS, diagnosis.ARMS)):
        raise ValueError("diagnosis30 does not contain the complete set of planned trials")
    all_pairs = paired((observed[key, model, "english"], observed[key, model, "lean"])
                       for key, model in product(cases, diagnosis.MODELS))
    excluded = {"mini-amc12-2001-p2", "final-f053", "mini-mathd-algebra-267"}
    sensitivity = paired((observed[key, model, "english"], observed[key, model, "lean"])
                         for key, model in product(cases.keys() - excluded, diagnosis.MODELS))
    show("diagnosis30 / English to Lean", all_pairs)
    show("diagnosis30 / excluding three ambiguous matches", sensitivity)
    if all_pairs != (90, 78, 81, 7, 4) or sensitivity[:3] != (81, 72, 73):
        raise ValueError(f"Unexpected diagnosis counts: {all_pairs}, {sensitivity}")


def main():
    rows = read_jsonl(DATA / "repair-cases.jsonl")
    for name, count, expected in (("one-shot-pilot", 16, (96, 60, 72, 23, 11)),
                                  ("one-shot-142", 142, (1702, 1069, 1171, 220, 118))):
        cases = {row["key"]: row for row in rows if row["experiment"] == name}
        if len(cases) != count or len({row["case"]["id"] for row in cases.values()}) != count:
            raise ValueError(f"Unexpected cases for {name}")
        result = repair_results(name, cases)
        if result != expected:
            raise ValueError(f"Unexpected paired totals for {name}: {result}")
    diagnosis_results()


if __name__ == "__main__":
    main()
