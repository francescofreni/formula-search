"""Generate connected, role-preserving nonisomorphic graph splits with reachable novelty."""

import argparse
import json
import random
from dataclasses import replace
from itertools import permutations
from pathlib import Path

from formula_search.derivation import derive
from formula_search.evaluator import Archive
from formula_search.graph import ADMG
from formula_search.suite import random_tasks
from post_training.branch import BranchEnvironment
from post_training.config import TrainingConfig
from post_training.prepare_causal import HELD_OUT, TRAIN, row


def structure(task):
    graph = ADMG.parse(task.graph)
    covariates = sorted(graph.nodes - {task.treatment, task.outcome})

    def key(order):
        ids = {
            n: i for i, n in enumerate((task.treatment, task.outcome, *order))
        }
        return (
            len(ids),
            tuple(sorted((ids[a], ids[b]) for a, b in graph.directed)),
            tuple(
                sorted(
                    tuple(sorted(ids[a] for a in edge))
                    for edge in graph.bidirected
                )
            ),
        )

    return min(key(order) for order in permutations(covariates))


def connected(graph):
    edges = list(graph.directed) + list(graph.bidirected)
    reached = {next(iter(graph.nodes))}
    for _ in graph.nodes:
        for a, b in edges:
            if a in reached or b in reached:
                reached.update((a, b))
    return reached == graph.nodes


def qualifies(task):
    if not connected(ADMG.parse_dag(task.graph)):
        return False
    menu = BranchEnvironment().reset(*task, max_cost=3)
    if len(menu) > 4400:
        return False
    random.seed(1701)
    baseline = row(task, "branch", max_cost=3)["baselines"][0]
    archive = Archive(task, include_bidirected=False)
    archive.submit(baseline)
    for proof in derive(*task, 3):
        idx = archive.submit(proof.formula).class_index
        # A single separating edge witnesses a positive-distance opportunity.
        if (
            idx is not None
            and archive.classes[idx].broken_by != archive.classes[0].broken_by
        ):
            return True
    return False


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("config", type=Path)
    p.add_argument("directory", type=Path)
    args = p.parse_args()
    out = args.directory.resolve()
    tasks = random_tasks(2000, 4, 0.43, 1701, include_bidirected=False)
    seen = {structure(t) for t in TRAIN + HELD_OUT}
    selected = []
    for task in tasks:
        key = structure(task)
        if key in seen:
            continue
        seen.add(key)
        if qualifies(task):
            selected.append(task)
        if len(selected) == 52:
            break
    if len(selected) != 52:
        raise RuntimeError(f"Only {len(selected)} qualifying graph structures")
    out.mkdir(parents=True, exist_ok=False)
    random.Random(9183).shuffle(selected)
    for split, tasks in [("train", selected[:40]), ("test", selected[40:])]:
        with (out / f"{split}.jsonl").open("w") as f:
            for task in tasks:
                test = split == "test"
                r = row(
                    task,
                    "branch",
                    max_cost=3,
                    seed=101 if test else 0,
                    epsilon=0.05 if test else 0.15,
                    delta=0.01 if test else 0.1,
                )
                f.write(json.dumps(r) + "\n")
    cfg = TrainingConfig.from_file(args.config)
    for seed in (11, 29):
        d = replace(cfg, max_steps=240, seed=seed, dp_warmup_steps=0).to_dict()
        d["model"]["max_seq_length"] = 32768
        d.update(train_file="train.jsonl", output_dir=f"run-{seed}")
        (out / f"config-{seed}.json").write_text(
            json.dumps(d, indent=2) + "\n"
        )


if __name__ == "__main__":
    main()
