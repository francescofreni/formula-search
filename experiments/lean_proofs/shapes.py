"""Reproducible positive cases selected using the archived criteria."""

import argparse
import json
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
from random import Random
from typing import Any

from formula_search.docalculus import Query
from formula_search.graph import ADMG
from formula_search.lean import LeanProject, Simplified, check, find_proof
from formula_search.lean.ir import Div, LeanExpr, Mul, Sum, variables
from formula_search.lean.simplify import regroup

from .archive import MODULES, NAMES, Shape, archive, expanded, specialize


def case(shape: Shape, mixed: bool, seed: int) -> tuple[ADMG, tuple[str, ...]]:
    rng = Random(f"{seed}:{shape.name}:{mixed}")
    binding = tuple(NAMES[: len(variables(shape.expr) | {"T", "Y"})])
    order = list(binding)
    for _ in range(2000):
        rng.shuffle(order)
        pairs = list(combinations(order, 2))
        edges = frozenset(rng.sample(pairs, rng.randint(1, len(pairs))))
        hidden = (
            frozenset([frozenset(rng.choice(pairs))]) if mixed else frozenset()
        )
        graph = ADMG(frozenset(order), edges, hidden)
        if shape.holds(expanded(graph), binding):
            return graph, binding
    raise ValueError(f"No graph for {shape.name}")


def reverse(expr: LeanExpr) -> LeanExpr:
    if isinstance(expr, Mul):
        return Mul(reverse(expr.right), reverse(expr.left))
    if isinstance(expr, Div):
        return Div(reverse(expr.numerator), reverse(expr.denominator))
    if isinstance(expr, Sum):
        return Sum(expr.variables, reverse(expr.body))
    return expr


def benchmark(
    shape: Shape, mixed: bool, seed: int, project: LeanProject | None
) -> dict[str, Any]:
    graph, binding = case(shape, mixed, seed)
    query = Query(frozenset("Y"), frozenset("T"))
    row: dict[str, Any] = {
        "shape": shape.name,
        "mixed": mixed,
        "edges": sorted(graph.directed),
        "latent": [sorted(e) for e in graph.bidirected],
    }
    variants = {"original": shape.expr, "reversed": reverse(shape.expr)}
    joined = regroup(shape.expr)
    if not joined.trivial:
        variants["joined"] = joined.after
    for name, expr in variants.items():
        proof = find_proof(graph, query, expr)
        row[name] = (
            "miss"
            if proof is None
            else "rewrite" if isinstance(proof, Simplified) else "direct"
        )
    if project:
        result = check(
            specialize(graph, shape, binding), project, modules=MODULES
        )
        row["archive"] = "verified" if result.accepted else "failed"
        if not result.accepted:
            row["error"] = result.output[:1500]
    return row


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    project = LeanProject.find() if args.lean else None
    if args.lean and not project:
        parser.error("Set PEARL_DOCALCULUS_DIR")
    cases = [(s, mixed) for s in archive() for mixed in (False, True)]
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(
            pool.map(
                lambda pair: benchmark(pair[0], pair[1], args.seed, project),
                cases,
            )
        )
    args.out.write_text(
        json.dumps({"seed": args.seed, "cases": rows}, indent=2) + "\n"
    )
    for key in ("original", "reversed", "joined", "archive"):
        print(key, Counter(r[key] for r in rows if key in r))
    if any("error" in row for row in rows):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
