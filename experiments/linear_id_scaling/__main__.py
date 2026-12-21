"""Time building and solving the linear system for growing DAGs.

One task is a (method, graph kind, number of variables d, degree bound k).
All variables are binary and the query is P(Y=1 | do(T=1)).

Methods:
    coefficients  exact coefficient matching in the CPT parameters.
    evaluation    random-point evaluation modulo primes, all formulas.
    symmetric     random-point evaluation, formulas invariant under
                  relabeling states only.

Graph kinds:
    complete  V0, ..., V{d-3}, T, Y in this order, with every forward edge
              (the covariates confound T and Y; the densest DAG).
    chain     T -> V0 -> ... -> V{d-3} -> Y (the sparsest connected DAG).

Usage, from ``code/``::

    python -m experiments.linear_id_scaling run --task INDEX --out DIR
    python -m experiments.linear_id_scaling list
    python -m experiments.linear_id_scaling summarize --out DIR [DIR ...]

``run`` rewrites ``DIR/task_INDEX.json`` before and after every phase, so a
task stopped for time or memory still records the sizes and the phase it
was in.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import resource
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

from discovery.dag import Dag
from linear_id import (
    DiscreteModel,
    build_system,
    homogeneous_basis,
    solve,
    solve_by_evaluation,
)

METHODS = ("coefficients", "evaluation", "symmetric")
KINDS = ("complete", "chain")
SIZES = tuple(range(3, 11))
DEGREES = (1, 2, 3)
TASKS = tuple(itertools.product(METHODS, KINDS, SIZES, DEGREES))


def graph(kind: str, d: int) -> Dag:
    """Return the DAG of one kind with ``d`` variables."""
    middle = [f"V{i}" for i in range(d - 2)]
    if kind == "complete":
        order = middle + ["T", "Y"]
        edges = [(a, b) for i, a in enumerate(order) for b in order[i + 1 :]]
    elif kind == "chain":
        order = ["T"] + middle + ["Y"]
        edges = list(itertools.pairwise(order))
    else:
        raise ValueError(f"Unknown graph kind {kind!r}.")
    return Dag.build(order, edges)


def _peak_mb() -> float:
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024


def run(index: int, out: Path) -> None:
    method, kind, d, k = TASKS[index]
    path = out / f"task_{index:03d}.json"
    n = 2**d
    record: dict[str, Any] = {
        "task": index,
        "method": method,
        "kind": kind,
        "d": d,
        "k": k,
        "N": n,
        "D_k": math.comb(n - 1 + k, k),
        "unknowns": 2 * math.comb(n - 1 + k, k),
        "seconds": {},
        "phase": None,
        "done": False,
    }

    def save() -> None:
        record["peak_mb"] = round(_peak_mb(), 1)
        path.write_text(json.dumps(record, indent=2) + "\n")

    def phase(name: str) -> float:
        record["phase"] = name
        save()
        return time.perf_counter()

    if method != "coefficients":
        _run_evaluation(record, method == "symmetric", kind, d, k, phase)
        save()
        return

    start = phase("model")
    model = DiscreteModel(graph(kind, d))
    joint = model.joint
    theta = model.target("T", "Y", 1, 1)
    record["seconds"]["model"] = time.perf_counter() - start
    record["eta_parameters"] = len(model.parameters)
    record["joint_terms_max"] = max(len(p) for p in joint)
    record["theta_terms"] = len(theta)

    start = phase("build")
    system = build_system(model, "T", "Y", 1, 1, k)
    record["seconds"]["build"] = time.perf_counter() - start
    record["rows"] = len(system.rows)

    start = phase("solve")
    space = solve(system)
    record["seconds"]["solve"] = time.perf_counter() - start
    record["kernel_dim"] = len(space.kernel_basis)
    record["vanishing_dim"] = len(space.vanishing_basis)
    record["formulas"] = len(space.formulas)

    record["seconds"]["total"] = sum(record["seconds"].values())
    record["phase"] = None
    record["done"] = True
    save()


def _run_evaluation(
    record: dict[str, Any],
    symmetric: bool,
    kind: str,
    d: int,
    k: int,
    phase: Callable[[str], float],
) -> None:
    """Time the basis, then the whole evaluation solve (which rebuilds it).

    ``solve`` is the time a user waits; ``basis`` is the part of it spent
    enumerating monomials and orbits.
    """
    start = phase("basis")
    model = DiscreteModel(graph(kind, d))
    basis = homogeneous_basis(model, "T", "Y", 1, 1, k, symmetric)
    record["seconds"]["basis"] = time.perf_counter() - start
    record["eta_parameters"] = len(model.parameters)
    record["basis_size"] = basis.size
    record["unknowns"] = 2 * basis.size
    del basis

    start = phase("solve")
    space = solve_by_evaluation(
        model, "T", "Y", 1, 1, k, symmetry=symmetric, seed=0
    )
    record["seconds"]["solve"] = time.perf_counter() - start
    record["rows"] = space.points
    record["primes"] = space.primes
    record["kernel_dim"] = len(space.kernel_basis)
    record["vanishing_dim"] = len(space.vanishing_basis)
    record["formulas"] = len(space.formulas)
    record["seconds"]["total"] = record["seconds"]["solve"]
    record["phase"] = None
    record["done"] = True


def summarize(outs: list[Path]) -> None:
    header = (
        f"{'method':13s}{'kind':9s}{'d':>3s}{'k':>3s}{'unknowns':>14s}"
        f"{'rows':>10s}{'build s':>10s}{'solve s':>10s}{'peak MB':>10s}"
        f"{'dim K':>7s}  status"
    )
    print(header)
    records = [
        json.loads(path.read_text())
        for out in outs
        for path in out.glob("task_*.json")
    ]
    order = {method: i for i, method in enumerate(METHODS)}
    records.sort(
        key=lambda r: (
            order[r.get("method", "coefficients")],
            r["kind"],
            r["d"],
            r["k"],
        )
    )
    for r in records:
        s = r["seconds"]
        status = "done" if r["done"] else f"stopped in {r['phase']}"
        build = s.get("build", s.get("basis", float("nan")))
        kernel = r.get("kernel_dim")
        print(
            f"{r.get('method', 'coefficients'):13s}{r['kind']:9s}"
            f"{r['d']:3d}{r['k']:3d}{r['unknowns']:14,d}"
            f"{r.get('rows', 0):10,d}{build:10.2f}"
            f"{s.get('solve', float('nan')):10.2f}"
            f"{r.get('peak_mb', 0):10.0f}"
            f"{'' if kernel is None else kernel:>7}  {status}"
        )


def main() -> None:
    parser = argparse.ArgumentParser(prog="linear_id_scaling")
    sub = parser.add_subparsers(dest="command", required=True)
    run_parser = sub.add_parser("run")
    run_parser.add_argument("--task", type=int, required=True)
    run_parser.add_argument("--out", type=Path, required=True)
    sub.add_parser("list")
    summary = sub.add_parser("summarize")
    summary.add_argument("--out", type=Path, required=True, nargs="+")
    args = parser.parse_args()
    if args.command == "run":
        args.out.mkdir(parents=True, exist_ok=True)
        run(args.task, args.out)
    elif args.command == "list":
        for i, task in enumerate(TASKS):
            print(i, *task)
    else:
        summarize(args.out)


if __name__ == "__main__":
    main()
