"""Summarize paired discovery performance and depth coverage for branch experiments."""

import argparse
import json
import random
from collections import defaultdict
from pathlib import Path
from statistics import fmean

from post_training.causal import score_collection


def read(path):
    return json.loads(path.read_text())


def jsonl(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def interval(values):
    rng = random.Random(431)
    boot = sorted(
        fmean(rng.choices(values, k=len(values))) for _ in range(10000)
    )
    return [fmean(values), boot[249], boot[9749]]


def load_runs(root):
    arms = {}
    training = {}
    for seed in (11, 29):
        run = root / f"run-{seed}"
        raw = read(run / "frozen.json")
        if "frozen" in arms and raw != arms["frozen"]:
            raise ValueError(
                "Matched frozen reference differs across the two runs"
            )
        arms["frozen"] = raw
        arms[str(seed)] = read(run / "trained.json")
        history = jsonl(run / "train/steps.jsonl")
        trials = [t for s in history for t in s["trials"]]
        assert len(history) == 240 and len(trials) == 960
        training[str(seed)] = {
            "attempts": len(trials),
            "discoveries_rewarded": sum(t["reward"] > 0 for t in trials),
            "updates": sum(s["grad_norm"] > 0 for s in history),
            "graphs_rewarded": len(
                {
                    s["graph"]
                    for s in history
                    if any(t["reward"] > 0 for t in s["trials"])
                }
            ),
        }
        by_pass = []
        for start in range(0, len(history), 40):
            examples = [
                t
                for step in history[start : start + 40]
                for t in step["trials"]
            ]
            valid = [t for t in examples if t["formula"] is not None]
            by_pass.append(
                dict(
                    valid=len(valid),
                    rewarded=sum(t["reward"] > 0 for t in examples),
                    three_rule_proofs=sum(t["proof_cost"] == 3 for t in valid),
                    three_choice_completions=sum(
                        sum(n > 1 for n in t["menu_sizes"]) == 3 for t in valid
                    ),
                )
            )
        training[str(seed)]["passes"] = by_pass
    return arms, training


def performance_by_arm(arms, cats):
    found = {}
    performance = {}
    for name, rows in arms.items():
        assert (
            len(rows) == len(cats)
            and {r["graph"] for r in rows} == cats.keys()
        )
        hits = set()
        for r in rows:
            c = cats[r["graph"]]
            assert len(r["trials"]) == 20
            for t in r["trials"]:
                if t["formula"] is None:
                    continue
                idx = str(c["lookup"][t["formula"]])
                cl = c["classes"][idx]
                assert t["proof_cost"] >= cl["min_cost"]
                assert (
                    sum(n > 1 for n in t["menu_sizes"]) >= cl["min_decisions"]
                )
                assert abs(cl["distance"] - t["distance_to_id"]) < 1e-9
                hits.add((r["graph"], idx))
        found[name] = hits
        performance[name] = dict(
            mean_pairwise_distance=fmean(
                r["mean_pairwise_distance"] for r in rows
            ),
            mean_distinct_formulas=fmean(r["distinct_formulas"] for r in rows),
            mean_total_novelty=fmean(r["total_novelty"] for r in rows),
            mean_best_distance=fmean(r["best_distance"] for r in rows),
            graphs_positive=sum(r["mean_pairwise_distance"] > 0 for r in rows),
            valid=sum(r["valid"] for r in rows),
            attempts=sum(len(r["trials"]) for r in rows),
            positive=sum(t["reward"] > 0 for r in rows for t in r["trials"]),
        )
    return performance, found


def depth_summary(cats, found):
    depth = {}
    split_diffs = defaultdict(list)
    at_two_vs_three = defaultdict(list)
    for dimension in ("min_cost", "min_decisions", "min_turns"):
        groups = defaultdict(list)
        for g, c in cats.items():
            alt = [v for v in c["classes"].values() if not v["baseline"]]
            two = [v["distance"] for v in alt if v[dimension] == 2]
            three = [v["distance"] for v in alt if v[dimension] == 3]
            if two and three:
                at_two_vs_three[dimension].append(fmean(three) - fmean(two))
            high = [v[dimension] for v in alt if v["distance"] >= 0.10]
            low = [v[dimension] for v in alt if v["distance"] < 0.10]
            if high and low:
                split_diffs[dimension].append(fmean(high) - fmean(low))
            for idx, cl in c["classes"].items():
                if not cl["baseline"]:
                    groups[cl[dimension]].append((g, idx, cl))
        depth[dimension] = {}
        for val, group in sorted(groups.items()):
            far = [(g, i, c) for g, i, c in group if c["distance"] >= 0.10]
            depth[dimension][val] = dict(
                classes=len(group),
                far=len(far),
                mean_distance=fmean(cl["distance"] for _, _, cl in group),
                expected_uniform_far=sum(
                    1 - (1 - c["mass"]) ** 20 for _, _, c in far
                ),
                found_far={
                    a: sum((g, i) in h for g, i, _ in far)
                    for a, h in found.items()
                },
            )

    def means(samples):
        return {
            k: dict(graphs=len(v), mean=fmean(v)) for k, v in samples.items()
        }

    return depth, means(split_diffs), means(at_two_vs_three)


def summarize(root):
    cats = {entry["graph"]: entry for entry in jsonl(root / "lengths.jsonl")}
    arms, training = load_runs(root)
    # Older run files contain trials but predate the final collection score.
    tasks = {r["graph"]: r for r in jsonl(root / "ds/test.jsonl")}
    for rows in arms.values():
        for row in rows:
            if "mean_pairwise_distance" not in row:
                row.update(
                    score_collection(
                        tasks[row["graph"]],
                        (t["formula"] for t in row["trials"]),
                    )
                )
    performance, found = performance_by_arm(arms, cats)
    depth, contrasts, distances = depth_summary(cats, found)
    per_graph = []
    for i, row in enumerate(arms["frozen"]):
        g = row["graph"]
        assert all(rows[i]["graph"] == g for rows in arms.values())
        per_graph.append(
            dict(
                graph=g,
                **{
                    a: rows[i]["mean_pairwise_distance"]
                    for a, rows in arms.items()
                },
            )
        )
    deltas = [(r["11"] + r["29"]) / 2 - r["frozen"] for r in per_graph]
    return dict(
        primary_metric="mean_pairwise_distance",
        training=training,
        performance=performance,
        paired_mean_delta_bootstrap=interval(deltas),
        per_graph=per_graph,
        depth=depth,
        graphwise_far_minus_near=contrasts,
        graphwise_distance_three_minus_two=distances,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("results", type=Path)
    a = p.parse_args()
    print(json.dumps(summarize(a.results), indent=2))
