"""Enumerate legal paths to measure reachable formula classes, proof costs, and decisions."""

import argparse
import json
import random
from copy import copy
from dataclasses import replace
from functools import cache
from pathlib import Path
from statistics import fmean

from hiprof import HPFalsifier

from distance_metric import DistanceConfig
from distance_metric.edges import resolve_edges, sample_topological_order
from distance_metric.estimator import _first_invalid
from formula_search.evaluator import Archive
from formula_search.graph import ADMG
from post_training.branch import BranchEnvironment
from post_training.causal import GRAPH_FAMILY, canonical_task
from post_training.data import load_data
from post_training.demonstrations import _cost


def terminal_paths(env, probability=1.0, turns=0, decisions=0):
    for index in range(env.count):
        child = copy(env)
        # The DP memo table is shared. The two mutable rollout lists belong to one path.
        if env.phase in ("premise", "transport"):
            child.pending = env.pending.copy()
            child.selected = env.selected.copy()
        p = probability / env.count
        n = decisions + int(env.count > 1)
        child.choose(index)
        if child.phase != "done":
            yield from terminal_paths(child, p, turns + 1, n)
        elif child.formula:
            yield child.formula, _cost(env.candidates[index]), turns + 1, n, p


def chain_panel(config):
    # Use the estimator's seeded graph-order and edge-order draws. Share the
    # same chains across formulas and reuse verdicts for repeated subgraphs.
    graph = ADMG.parse(config.graph)
    order_rng = random.Random(f"{config.seed}:topological_orders")
    edge_rng = random.Random(f"{config.seed}:chains")

    @cache
    def options(order):
        return resolve_edges(
            replace(config, topological_order=order)
        ).optional_edges

    chains = []
    for _ in range(config.n_chains):
        order, _ = sample_topological_order(graph, order_rng)
        edges = options(order)
        perm = edge_rng.sample(edges, len(edges))
        chains.append([tuple(sorted(perm[:k])) for k in range(len(perm) + 1)])

    def boundaries(formula):
        @cache
        def valid(edges):
            g = "; ".join((config.graph, *edges))
            return bool(
                HPFalsifier(g).check(
                    config.target, formula, target_bound=config.target_bound
                )
            )

        if not valid(()):
            raise ValueError(f"Formula failed on base graph: {formula}")
        return [
            _first_invalid(len(c) - 1, lambda k, c=c: valid(c[k]))
            for c in chains
        ]

    ref = boundaries(config.formulas[0])

    def score(formula):
        return fmean(
            abs(a - b) / max(a, b)
            for a, b in zip(ref, boundaries(formula), strict=True)
        )

    return score


def catalog(row):
    task = canonical_task(row["graph"], row["treatment"], row["outcome"])
    random.seed(row["distance_seed"])
    env = BranchEnvironment()
    env.reset(**row)
    baseline = row["baselines"][0]
    archive = Archive(task, include_bidirected=False)
    archive.submit(baseline)
    distance = chain_panel(
        DistanceConfig(
            include_bidirected=False,
            graph=task.graph,
            target=task.target,
            formulas=(baseline, baseline),
            seed=row["distance_seed"],
            epsilon=row["epsilon"],
            delta=row["delta"],
        )
    )
    lookup = {}
    classes = {}
    for formula, cost, turns, n, p in terminal_paths(env):
        if formula not in lookup:
            idx = archive.submit(formula).class_index
            if idx is None:
                raise RuntimeError("Replayed proof failed verification")
            lookup[formula] = idx
        idx = lookup[formula]
        if idx not in classes:
            score = 0.0 if idx == 0 else distance(formula)
            classes[idx] = dict(
                representative=formula,
                distance=score,
                baseline=idx == 0,
                min_cost=cost,
                min_turns=turns,
                min_decisions=n,
                mass=0.0,
                paths=0,
            )
        c = classes[idx]
        c["min_cost"] = min(c["min_cost"], cost)
        c["min_turns"] = min(c["min_turns"], turns)
        c["min_decisions"] = min(c["min_decisions"], n)
        c["mass"] += p
        c["paths"] += 1
    return dict(
        graph_family=GRAPH_FAMILY,
        graph=row["graph"],
        classes=classes,
        lookup=lookup,
        uniform_dead_end=max(
            0.0, 1 - sum(c["mass"] for c in classes.values())
        ),
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dataset", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    with args.output.open("x") as f:
        for row in load_data(args.dataset).rows:
            entry = catalog(row)
            f.write(json.dumps(entry) + "\n")
            f.flush()
            print(row["graph"], len(entry["classes"]), flush=True)


if __name__ == "__main__":
    main()
