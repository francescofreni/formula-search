"""Generate connected, role-preserving nonisomorphic graph splits with reachable novelty."""

import argparse
import json
import random
from copy import copy
from dataclasses import replace
from itertools import permutations
from pathlib import Path
from shutil import copyfile

from formula_search.evaluator import Archive, Task
from formula_search.graph import ADMG
from formula_search.suite import random_tasks
from post_training.branch import BranchEnvironment
from post_training.config import TrainingConfig
from post_training.data import load_data
from post_training.prepare_causal import HELD_OUT, TRAIN, row

FOUR_NODE_SPLIT = Path(__file__).parent / "results/branch-dag-v1/ds"
TRAIN_COUNTS = {3: 4, 4: 16, 5: 16, 6: 4}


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
    env = BranchEnvironment()
    opening = env.reset(*task, max_cost=3)
    if len(opening) > 4400:
        return False
    # A small rule menu can open a very large list of premise formulas.
    # Reserve the rest of the 32k context for instructions, history and transport.
    if any(
        len(opening) + len(copy(env).choose(i)) > 24_000
        for i in range(env.count)
    ):
        return False
    random.seed(1701)
    baseline = row(task, "branch", max_cost=3)["baselines"][0]
    archive = Archive(task, include_bidirected=False)
    archive.submit(baseline)
    for cost in range(4):
        for proof in env.search.layer(task.query, cost):
            idx = archive.submit(proof.formula).class_index
            # A single separating edge witnesses a positive-distance opportunity.
            if (
                idx is not None
                and archive.classes[idx].broken_by
                != archive.classes[0].broken_by
            ):
                return True
    return False


def saved_tasks(split):
    return [
        Task(r["graph"], r["treatment"], r["outcome"])
        for r in load_data(FOUR_NODE_SPLIT / f"{split}.jsonl").rows
    ]


def training_tasks():
    seen = {structure(t) for t in TRAIN + HELD_OUT + saved_tasks("test")}
    selected = []
    for size, count in TRAIN_COUNTS.items():
        # Retain a subset of the original, already shuffled four-node training set.
        candidates = (
            saved_tasks("train")
            if size == 4
            else random_tasks(
                200, size, 0.43, 1701 + size, include_bidirected=False
            )
        )
        group = []
        for task in candidates:
            key = structure(task)
            if key in seen:
                continue
            seen.add(key)
            if qualifies(task):
                group.append(task)
            if len(group) == count:
                break
        if len(group) != count:
            raise RuntimeError(
                f"Found {len(group)} of {count} qualifying {size}-node DAGs"
            )
        selected.extend(group)
    random.Random(9183).shuffle(selected)
    return selected


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("config", type=Path)
    p.add_argument("directory", type=Path)
    args = p.parse_args()
    out = args.directory.resolve()
    train = training_tasks()
    out.mkdir(parents=True, exist_ok=False)
    with (out / "train.jsonl").open("w") as stream:
        for task in train:
            stream.write(json.dumps(row(task, "branch", max_cost=3)) + "\n")
    copyfile(FOUR_NODE_SPLIT / "test.jsonl", out / "test.jsonl")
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
