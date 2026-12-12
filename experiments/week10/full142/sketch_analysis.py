"""Summarize archived English-sketch outcomes and bootstrap theorem-level intervals."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
MODELS = ("luna", "sol", "astra")
KINDS = ("syntax", "name", "type", "omission")
SCORED = {"passed", "proof_policy", "lean_syntax_error", "lean_error"}


def read_pairs():
    manifests = HERE.parent / "data/repair-cases.jsonl"
    results = HERE.parent / "results/one-shot-142.jsonl"
    cases = {}
    for line in manifests.read_text(encoding="utf-8").splitlines():
        record = json.loads(line)
        if record["experiment"] == "one-shot-142":
            cases[record["key"]] = record
    observed = {}
    for line in results.read_text(encoding="utf-8").splitlines():
        record = json.loads(line)
        cell = tuple(record[key] for key in ("case", "requested_model", "condition", "presentation"))
        if cell in observed:
            raise ValueError(f"Duplicate trial: {cell}")
        observed[cell] = record
    rows = []
    for key, model, condition, arm in sorted(observed):
        if arm != "formal":
            continue
        formal = observed[key, model, condition, "formal"]
        sketch = observed[key, model, condition, "sketch"]
        record = cases[key]
        case = record["case"]
        rows.append(dict(id=case["id"], source=case["source"], kind=case["kind"],
                         model=model.removeprefix("gpt-6-"), condition=condition,
                         alignment=record["sketch"]["alignment"],
                         formal=formal["status"], sketch=sketch["status"],
                         formal_by=formal["starts_with_by"], sketch_by=sketch["starts_with_by"]))
    if len(rows) != 1704 or len(observed) != 2 * len(rows):
        raise ValueError("Expected both arms of all 1,704 planned comparisons")
    return rows


def summarize(rows):
    paired = [r for r in rows if r["formal"] in SCORED and r["sketch"] in SCORED]
    groups = defaultdict(lambda: defaultdict(lambda: [0, 0]))
    counts = Counter()
    for r in paired:
        f, s = (int(r[a] == "passed") for a in ("formal", "sketch"))
        counts[f, s] += 1
        cluster = groups[r["source"], r["kind"]][r["id"]]
        cluster[0] += s - f
        cluster[1] += 1
    # Resample theorems with replacement within source × mutation type.
    # Keep every observed model/condition pair of each sampled theorem together.
    rng = np.random.default_rng(142)
    sums = np.zeros((20000, 2), dtype=int)
    for stratum in sorted(groups):
        values = np.array(list(groups[stratum].values()))
        samples = rng.integers(len(values), size=(len(sums), len(values)))
        sums += values[samples].sum(axis=1)
    limits = np.percentile(100 * sums[:, 0] / sums[:, 1], [2.5, 97.5])
    n = len(paired)
    g, l = counts[0, 1], counts[1, 0]
    return dict(n=n, formal=counts[1, 1]+l, sketch=counts[1, 1]+g, gains=g, losses=l,
                delta=round(100*(g-l)/n, 2), interval=limits.round(2).tolist(),
                gain_missing_by=sum(r["sketch"]=="passed" and not r["formal_by"] for r in paired),
                loss_missing_by=sum(r["formal"]=="passed" and not r["sketch_by"] for r in paired))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figure", type=Path, help="save a model-by-error interval plot")
    args = parser.parse_args()
    rows = read_pairs()
    report = {"all": summarize(rows)}
    for key in ("model", "kind", "source", "condition", "alignment"):
        report[key] = {v: summarize([r for r in rows if r[key] == v])
                       for v in sorted({r[key] for r in rows})}
    for key in ("kind", "condition"):
        report["model_" + key] = {
            m: {v: summarize([r for r in rows if r["model"] == m and r[key] == v])
                for v in sorted({r[key] for r in rows})} for m in MODELS}
    if args.figure:
        plot_intervals(report["model_kind"], args.figure)
    print(json.dumps(report, indent=2))


def plot_intervals(results, path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    fig, axes = plt.subplots(1, 3, sharex=True, sharey=True, figsize=(9.8, 3.6))
    for ax, model in zip(axes, MODELS):
        ax.axvline(0, color="#666666", linewidth=1)
        for y, kind in enumerate(KINDS):
            row = results[model][kind]
            lo, hi = row["interval"]
            ax.plot([lo, hi], [y, y], color="#28617a", lw=2)
            ax.plot(row["delta"], y, "o", color="#113849", markersize=6)
        ax.set_title(model.title())
        ax.set_xticks([-10, 0, 10, 20])
        ax.set_xlim(-13, 20)
        ax.grid(axis="x", alpha=.15)
        ax.spines[["top", "right", "left"]].set_visible(False)
        ax.tick_params(axis="y", length=0)
    axes[0].set_yticks(range(4), ["Syntax", "Name reference", "Type mismatch", "Missing step"])
    axes[0].set_ylim(3.6, -.6)
    fig.suptitle("Pass-rate change after adding a flawed English proof sketch")
    fig.supxlabel("Paired difference in percentage points, with 95% theorem-bootstrap intervals", fontsize=10)
    fig.tight_layout()
    fig.savefig(path, dpi=180, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    main()
