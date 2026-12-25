"""Every sparse DAG on which a formula with sets of variables is valid,
compared with its exact condition.

Validity is closed under deleting edges, so the valid DAGs with ``m`` edges
are among the one-edge extensions of the valid DAGs with ``m - 1`` edges.
``python -m experiments.linear_id_nontrivial.set_sparse EXACT OUT --sizes 2,2``
grows them level by level, one per class of renamings, until ``--edges`` or
``--seconds`` is reached, and writes the graphs where validity and the
condition of ``EXACT`` differ. Every finished level is complete.
"""

from __future__ import annotations

import argparse
import itertools
import json
import time
from collections.abc import Iterator
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

from discovery.loop.criterion_lang import holds_condition
from experiments.linear_id_nontrivial.set_check import (
    Sizes,
    bind_sets,
    canonical,
    latent_parents,
    members,
    valid,
)
from experiments.linear_id_nontrivial.terms import formula
from linear_id.admg import ADMG

CHUNK = 100
NONE: frozenset[tuple[str, str]] = frozenset()


def extensions(keys: list[str], sizes: Sizes) -> list[str]:
    """The one-edge extensions of the graphs, one per class of renamings."""
    nodes = _nodes(sizes)
    found = set()
    for key in keys:
        graph = ADMG.from_key(nodes, key)
        for u, v in itertools.permutations(nodes, 2):
            if (u, v) in graph.directed or _reaches(graph, v, u):
                continue
            bigger = ADMG(nodes, graph.directed | {(u, v)}, NONE)
            found.add(canonical(bigger, sizes))
    return sorted(found)


def _nodes(sizes: Sizes) -> tuple[str, ...]:
    sets = members(sizes)
    return ("T", "Y", *sets["A"], *sets["B"])


def _reaches(graph: ADMG, start: str, end: str) -> bool:
    stack, seen = [start], {start}
    while stack:
        node = stack.pop()
        if node == end:
            return True
        for u, v in graph.directed:
            if u == node and v not in seen:
                seen.add(v)
                stack.append(v)
    return False


def _extend(task: tuple[list[str], Sizes]) -> list[str]:
    return extensions(*task)


def _check(
    task: tuple[dict[str, Any], Sizes, list[str]],
) -> list[tuple[str, bool, bool]]:
    data, sizes, keys = task
    sets = members(sizes)
    expr = bind_sets(formula(data["term"]), sets)
    roles = {"t": ("T",), "y": ("Y",), "a": sets["A"], "b": sets["B"]}
    binding = {
        r: roles[r] for r in ("t", "y", "a", "b")[: 2 + len(data["drops"])]
    }
    out = []
    for key in keys:
        graph = ADMG.from_key(_nodes(sizes), key)
        holds = holds_condition(data, latent_parents(graph), binding)
        out.append((key, bool(valid(expr, graph)), holds))
    return out


def _chunks(keys: list[str]) -> Iterator[list[str]]:
    for i in range(0, len(keys), CHUNK):
        yield keys[i : i + CHUNK]


def main() -> int:
    parser = argparse.ArgumentParser(prog="set_sparse")
    parser.add_argument("exact", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--sizes", default="2,2")
    parser.add_argument("--edges", type=int, default=15)
    parser.add_argument("--seconds", type=float, default=600.0)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    data = json.loads(args.exact.read_text())
    a, b = (int(x) for x in args.sizes.split(","))
    sizes = (a, b)
    level = [canonical(ADMG(_nodes(sizes), NONE, NONE), sizes)]
    report: dict[str, Any] = {"levels": [], "missed": [], "wrong": []}
    start = time.time()
    with ProcessPoolExecutor(args.jobs) as pool:
        for edges in range(args.edges + 1):
            good, missed, wrong = [], [], []
            tasks = [(data, sizes, c) for c in _chunks(level)]
            for rows in pool.map(_check, tasks):
                good += [k for k, v, _ in rows if v]
                missed += [k for k, v, h in rows if v and not h]
                wrong += [k for k, v, h in rows if h and not v]
            report["levels"].append(
                {"edges": edges, "tested": len(level), "valid": len(good)}
            )
            report["missed"] += missed
            report["wrong"] += wrong
            args.out.write_text(json.dumps(report, indent=1))
            print(
                f"{args.exact.stem} {args.sizes} edges {edges}: "
                f"tested {len(level)} valid {len(good)} "
                f"missed {len(missed)} {missed[:3]} wrong {len(wrong)}",
                flush=True,
            )
            if not good or time.time() - start > args.seconds:
                break
            grown = pool.map(_extend, [(c, sizes) for c in _chunks(good)])
            level = sorted(set(itertools.chain.from_iterable(grown)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
