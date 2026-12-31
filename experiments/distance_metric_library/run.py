"""Evaluate the chain distance on library formulas.

Experiments, run from the repository root:

    python -m experiments.distance_metric_library exact   # Tier A tables
    python -m experiments.distance_metric_library a1      # coverage
    python -m experiments.distance_metric_library a2      # error vs epsilon
    python -m experiments.distance_metric_library b1      # 19x19 matrix
    python -m experiments.distance_metric_library b2      # linear scans
    python -m experiments.distance_metric_library b3      # hypotheses

``a1``/``a2`` need ``exact``; ``b2``/``b3`` need ``b1``. Results go to
``experiments/distance_metric_library/results/<experiment>/``.
"""

from __future__ import annotations

import argparse
import csv
import json
import random
import sys
from dataclasses import asdict, replace
from datetime import datetime, timezone
from itertools import combinations
from math import sqrt
from pathlib import Path
from statistics import mean, pstdev
from time import perf_counter

import numpy as np
from hiprof import HPFalsifier

from distance_metric import (
    DistanceConfig,
    DistanceResult,
    estimate_distance,
    resolve_edges,
)
from distance_metric.estimator import profile_distance

from .analysis import (
    average_linkage_order,
    equal_functionals,
    factor_jaccard,
    heatmap_svg,
    mean_matrix,
    spearman,
    to_matrix,
    triangle_violations,
)
from .exact import exact_distances
from .oracle import agreement, discrete_table, hiprof_table
from .reference import TIER_A, TIER_A_ORDER, TIER_B

RESULTS = Path(__file__).resolve().parent / "results"
TARGET_BOUND = 1e-14
EPSILON = 0.05
DELTA = 0.01


def _out(name: str) -> Path:
    path = RESULTS / name
    path.mkdir(parents=True, exist_ok=True)
    return path


def _write(path: Path, data: object) -> None:
    path.write_text(json.dumps(data, indent=2, default=str) + "\n")
    print(f"Wrote {path}")


def _key(pair: tuple[int, int]) -> str:
    return f"{pair[0]},{pair[1]}"


def _unkey(text: str) -> tuple[int, int]:
    first, second = text.split(",")
    return int(first), int(second)


def _stamp() -> str:
    return datetime.now(timezone.utc).isoformat()


# ------------------------------------------------------------------ Tier A


def pair_scores(result: DistanceResult) -> dict[tuple[int, int], float]:
    profiles = np.array([c.boundaries for c in result.chains]).T
    return {
        (i, j): profile_distance(profiles[i], profiles[j])
        for i, j in combinations(range(result.n_formulas), 2)
    }


def tier_a_config(epsilon: float = EPSILON, seed: int = 0) -> DistanceConfig:
    base = DistanceConfig(
        graph=TIER_A.graph,
        target=TIER_A.target,
        formulas=TIER_A.formulas,
        topological_order=TIER_A_ORDER,
        target_bound=TARGET_BOUND,
        include_bidirected=True,
    )
    edges = resolve_edges(base).optional_edges
    return replace(
        base,
        optional_edges=edges,
        topological_order=None,
        epsilon=epsilon,
        delta=DELTA,
        seed=seed,
    )


def run_exact(_: argparse.Namespace) -> None:
    config = tier_a_config()
    edges = config.optional_edges
    assert edges is not None
    start = perf_counter()
    hiprof = hiprof_table(
        config.graph, config.target, config.formulas, edges, TARGET_BOUND
    )
    discrete = discrete_table(
        config.graph,
        TIER_A.treatment,
        TIER_A.outcome,
        TIER_A.expressions,
        edges,
    )
    disagreements = agreement(hiprof, discrete)
    n = len(config.formulas)
    exact = exact_distances(hiprof, len(edges))
    exact_discrete = exact_distances(discrete, len(edges))
    _write(
        _out("exact") / "exact.json",
        {
            "created": _stamp(),
            "graph": config.graph,
            "target": config.target,
            "labels": TIER_A.labels,
            "formulas": config.formulas,
            "procedures": TIER_A.procedures,
            "optional_edges": edges,
            "n_subgraphs": len(hiprof),
            "valid_subgraphs": {
                "hiprof": [
                    sum(v[i] for v in hiprof.values()) for i in range(n)
                ],
                "discrete": [
                    sum(v[i] for v in discrete.values()) for i in range(n)
                ],
            },
            "oracle_disagreements": disagreements,
            "hiprof": {
                k: (
                    {_key(p): v for p, v in val.items()}
                    if isinstance(val, dict)
                    else val
                )
                for k, val in asdict(exact).items()
            },
            "discrete": {
                k: (
                    {_key(p): v for p, v in val.items()}
                    if isinstance(val, dict)
                    else val
                )
                for k, val in asdict(exact_discrete).items()
            },
            "elapsed_seconds": perf_counter() - start,
        },
    )
    for pair, value in exact.chain_binary.items():
        names = " vs ".join(TIER_A.labels[i] for i in pair)
        print(f"{names:20} chain={value:.4f} graph={exact.graph[pair]:.4f}")
    print(
        f"Oracle disagreements: {len(disagreements)}; non-monotone chains: "
        f"{exact.nonmonotone_chains}; cells: {exact.nonmonotone_cells}"
    )


def _load_exact() -> dict[tuple[int, int], float]:
    data = json.loads((RESULTS / "exact" / "exact.json").read_text())
    return {_unkey(k): v for k, v in data["hiprof"]["chain_binary"].items()}


def _coverage_runs(epsilon: float, seeds: range) -> dict:
    truth = _load_exact()
    rows = []
    for seed in seeds:
        result = estimate_distance(
            tier_a_config(epsilon, seed), record_chains=True
        )
        estimates = pair_scores(result)
        errors = {pair: estimates[pair] - truth[pair] for pair in truth}
        rows.append(
            {
                "seed": seed,
                "estimates": {_key(p): v for p, v in estimates.items()},
                "errors": {_key(p): v for p, v in errors.items()},
                "all_pairs_covered": all(
                    abs(e) < epsilon for e in errors.values()
                ),
                "verifier_calls": result.verifier_calls,
                "verifier_call_budget": result.verifier_call_budget,
                "elapsed_seconds": result.elapsed_seconds,
            }
        )
        print(
            f"eps={epsilon} seed={seed}: max |error| "
            f"{max(abs(e) for e in errors.values()):.4f}",
            flush=True,
        )
    pairs = {}
    for pair in truth:
        errs = [row["errors"][_key(pair)] for row in rows]
        pairs[_key(pair)] = {
            "labels": [TIER_A.labels[i] for i in pair],
            "exact": truth[pair],
            "mean_estimate": truth[pair] + mean(errs),
            "bias": mean(errs),
            "sd": pstdev(errs),
            "rmse": sqrt(mean(e * e for e in errs)),
            "max_abs_error": max(abs(e) for e in errs),
            "coverage": mean(abs(e) < epsilon for e in errs),
        }
    n_chains = tier_a_config(epsilon).n_chains
    return {
        "created": _stamp(),
        "epsilon": epsilon,
        "delta": DELTA,
        "n_chains": n_chains,
        "n_seeds": len(rows),
        "pairs": pairs,
        "family_coverage": mean(row["all_pairs_covered"] for row in rows),
        "mean_verifier_calls": mean(row["verifier_calls"] for row in rows),
        "verifier_call_budget": rows[0]["verifier_call_budget"],
        "mean_elapsed_seconds": mean(row["elapsed_seconds"] for row in rows),
        "runs": rows,
    }


def run_a1(args: argparse.Namespace) -> None:
    summary = _coverage_runs(EPSILON, range(args.seeds))
    _write(_out("a1") / "a1.json", summary)
    for row in summary["pairs"].values():
        print(
            f"{' vs '.join(row['labels']):20} exact={row['exact']:.4f} "
            f"bias={row['bias']:+.4f} sd={row['sd']:.4f} "
            f"coverage={row['coverage']:.2f}"
        )
    print(f"Family coverage: {summary['family_coverage']:.2f}")


def run_a2(args: argparse.Namespace) -> None:
    out = {}
    for epsilon in (0.1, 0.05, 0.025):
        summary = _coverage_runs(epsilon, range(args.seeds))
        summary.pop("runs")
        out[str(epsilon)] = summary
        worst = max(row["rmse"] for row in summary["pairs"].values())
        print(
            f"eps={epsilon}: N={summary['n_chains']} worst RMSE={worst:.4f} "
            f"RMSE*sqrt(N)={worst * sqrt(summary['n_chains']):.3f}"
        )
    _write(_out("a2") / "a2.json", out)


# ------------------------------------------------------------------ Tier B


def tier_b_config(seed: int = 0) -> DistanceConfig:
    n_pairs = len(TIER_B.formulas) * (len(TIER_B.formulas) - 1) // 2
    return DistanceConfig(
        graph=TIER_B.graph,
        target=TIER_B.target,
        formulas=TIER_B.formulas,
        epsilon=EPSILON,
        # Union bound: each of the pair estimates misses by >= epsilon
        # with probability at most DELTA / n_pairs.
        delta=DELTA / n_pairs,
        target_bound=TARGET_BOUND,
        include_bidirected=True,
        seed=seed,
    )


def run_b1(args: argparse.Namespace) -> None:
    n = len(TIER_B.formulas)
    out = _out("b1")
    runs = []
    for seed in range(args.seeds):
        config = tier_b_config(seed)
        result = estimate_distance(config, record_chains=True)
        estimates = pair_scores(result)
        chains = [
            {"edges": c.edges, "boundaries": c.boundaries}
            for c in result.chains
        ]
        (out / f"chains_seed{seed}.json").write_text(json.dumps(chains))
        runs.append(
            {
                "seed": seed,
                "pair_distances": {_key(p): v for p, v in estimates.items()},
                "mean_boundaries": [
                    mean(c.boundaries[i] for c in result.chains)
                    for i in range(n)
                ],
                "chain_lengths": sorted({len(c.edges) for c in result.chains}),
                "verifier_calls": result.verifier_calls,
                "verifier_call_budget": result.verifier_call_budget,
                "verifier_failure_bound": result.verifier_failure_bound,
                "elapsed_seconds": result.elapsed_seconds,
                "distinct_orders": len(result.topological_order_counts),
            }
        )
        print(
            f"seed={seed}: {result.n_chains} chains, "
            f"{result.verifier_calls} calls, "
            f"{result.elapsed_seconds:.1f}s",
            flush=True,
        )
    config = tier_b_config()
    _write(
        out / "b1.json",
        {
            "created": _stamp(),
            "graph": config.graph,
            "target": config.target,
            "labels": TIER_B.labels,
            "formulas": config.formulas,
            "procedures": TIER_B.procedures,
            "epsilon": config.epsilon,
            "delta_per_pair": config.delta,
            "family_delta": DELTA,
            "n_chains": config.n_chains,
            "runs": runs,
        },
    )


def _load_b1() -> dict:
    return json.loads((RESULTS / "b1" / "b1.json").read_text())


def run_b2(args: argparse.Namespace) -> None:
    """Re-verify every position of recorded chains, without binary search."""
    data = _load_b1()
    chains = json.loads((RESULTS / "b1" / "chains_seed0.json").read_text())[
        : args.chains
    ]
    graph, target = data["graph"], data["target"]
    formulas = data["formulas"]
    state = random.getstate()
    random.seed("b2:verification")
    mismatches, nonmonotone, calls = [], 0, 0
    try:
        for index, chain in enumerate(chains):
            edges = chain["edges"]
            verdicts = []
            for k in range(len(edges) + 1):
                falsifier = HPFalsifier("; ".join((graph, *edges[:k])))
                calls += len(formulas)
                verdicts.append(
                    [
                        bool(
                            falsifier.check(
                                target, f, target_bound=TARGET_BOUND
                            )
                        )
                        for f in formulas
                    ]
                )
            broken = False
            for i, recorded in enumerate(chain["boundaries"]):
                valid = [k for k in range(len(edges) + 1) if verdicts[k][i]]
                first_invalid = next(
                    (k for k in range(len(edges) + 1) if not verdicts[k][i]),
                    len(edges) + 1,
                )
                if valid != list(range(first_invalid)):
                    broken = True
                if first_invalid != recorded:
                    mismatches.append(
                        {
                            "chain": index,
                            "formula": i,
                            "binary": recorded,
                            "linear": first_invalid,
                        }
                    )
            nonmonotone += broken
            if index % 20 == 19:
                print(f"{index + 1} chains scanned", flush=True)
    finally:
        random.setstate(state)
    _write(
        _out("b2") / "b2.json",
        {
            "created": _stamp(),
            "n_chains": len(chains),
            "verifier_calls": calls,
            "boundary_mismatches": mismatches,
            "nonmonotone_chains": nonmonotone,
        },
    )
    print(
        f"{len(chains)} chains: {len(mismatches)} boundary mismatches, "
        f"{nonmonotone} non-monotone chains"
    )


def run_b3(_: argparse.Namespace) -> None:
    data = _load_b1()
    labels = data["labels"]
    n, eps = len(labels), data["epsilon"]
    matrices = [
        to_matrix({_unkey(k): v for k, v in run["pair_distances"].items()}, n)
        for run in data["runs"]
    ]
    d = mean_matrix(matrices)
    pairs = list(combinations(range(n), 2))
    index = {label: i for i, label in enumerate(labels)}
    kind = [label.split("{")[0] for label in labels]
    exprs = TIER_B.expressions
    equal = equal_functionals(
        exprs, sorted({v for e in TIER_B.edges for v in e}), "T", "Y"
    )
    adjust = [i for i in range(n) if kind[i] == "AD"]
    front = [i for i in range(n) if kind[i] == "FD"]
    within_ad = [d[i][j] for i, j in combinations(adjust, 2)]
    ad_fd = [d[i][j] for i in adjust for j in front]
    off = [d[i][j] for i, j in pairs]
    boundaries = [
        mean(run["mean_boundaries"][i] for run in data["runs"])
        for i in range(n)
    ]
    twins = []
    for i in adjust:
        twin = "ID" + labels[i][2:]
        if twin in index:
            j = index[twin]
            twins.append(
                {
                    "adjustment": labels[i],
                    "id": twin,
                    "distance": d[i][j],
                    "equal_functionals": (min(i, j), max(i, j)) in equal,
                }
            )
    proxy = [factor_jaccard(exprs[i], exprs[j]) for i, j in pairs]
    rho = spearman(proxy, off)
    seed_spread = max(pstdev([m[i][j] for m in matrices]) for i, j in pairs)
    hypotheses = {
        "H0 equal functionals have distance < epsilon": all(
            d[i][j] < eps for i, j in equal
        ),
        "H1 every per-seed matrix satisfies the triangle inequality": all(
            triangle_violations(m) == 0 for m in matrices
        ),
        "H2 adjustment sets are closer to each other than to front-door": (
            max(within_ad) < min(ad_fd)
        ),
        "H3 adjustment vs front-door is above the mean distance": (
            mean(ad_fd) > mean(off)
        ),
        "H4 non-equal nested ID twins are at least epsilon from adjustment": all(
            t["distance"] > eps for t in twins if not t["equal_functionals"]
        ),
        "H5 the g-formula has the shortest mean valid prefix": (
            boundaries[index["G"]] == min(boundaries)
        ),
        "H6 distance correlates positively with factor-set Jaccard": rho > 0,
    }
    order = average_linkage_order(d)
    clustered = [[d[i][j] for j in order] for i in order]
    out = _out("b3")
    (out / "heatmap.svg").write_text(
        heatmap_svg(
            clustered,
            [labels[i] for i in order],
            "Tier B chain distance (mean of seeds, average-linkage order)",
        )
    )
    with (out / "matrix.csv").open("w", newline="") as handle:
        writer = csv.writer(handle)
        writer.writerow(["", *labels])
        for label, row in zip(labels, d, strict=True):
            writer.writerow([label, *(f"{v:.6f}" for v in row)])
    _write(
        out / "b3.json",
        {
            "created": _stamp(),
            "hypotheses": hypotheses,
            "equal_functional_pairs": [
                [labels[i], labels[j], d[i][j]] for i, j in sorted(equal)
            ],
            "within_adjustment": [min(within_ad), max(within_ad)],
            "adjustment_vs_frontdoor": [min(ad_fd), max(ad_fd)],
            "mean_off_diagonal": mean(off),
            "twins": twins,
            "mean_boundaries": dict(zip(labels, boundaries, strict=True)),
            "mean_distance_to_others": {
                labels[i]: sum(d[i]) / (n - 1) for i in range(n)
            },
            "spearman_factor_jaccard": rho,
            "max_seed_sd": seed_spread,
            "cluster_order": [labels[i] for i in order],
        },
    )
    for name, passed in hypotheses.items():
        print(f"{'PASS' if passed else 'FAIL'}  {name}")


EXPERIMENTS = {
    "exact": run_exact,
    "a1": run_a1,
    "a2": run_a2,
    "b1": run_b1,
    "b2": run_b2,
    "b3": run_b3,
}


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("experiment", choices=EXPERIMENTS)
    parser.add_argument("--seeds", type=int, default=None)
    parser.add_argument("--chains", type=int, default=200)
    args = parser.parse_args(argv)
    if args.seeds is None:
        args.seeds = {"a1": 100, "a2": 50, "b1": 5}.get(args.experiment, 1)
    EXPERIMENTS[args.experiment](args)


if __name__ == "__main__":
    main(sys.argv[1:])
