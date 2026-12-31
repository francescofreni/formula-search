"""Every DAG over the treatment, the outcome and a few summed variables:
is a formula with sets of variables valid exactly when its condition holds?

``python -m experiments.linear_id_nontrivial.set_exhaustive EXACT... --out DIR``
evaluates the formula of each ``exact_*.json`` on random positive binary
models of all DAGs at once (one DAG per class of renamings, or ``--sample``
random DAGs, for more than four summed variables) and compares it
with the effect. A DAG is numerically valid when they agree to
``TOLERANCE`` on two models. The condition is then evaluated on every
numerically valid DAG, and with ``--wrong`` on the others too. Each
disagreement is decided again by the exact test
(:func:`experiments.linear_id_nontrivial.set_check.valid`), so rounding can
hide a missed DAG only if it makes a valid one look invalid. With
``--hidden K``, every DAG has ``K`` more binary variables, which neither the
formula nor the condition mentions; without ``--sample`` these are different
common causes of at least two variables, in all DAGs with at most
``--edges`` edges.
"""

from __future__ import annotations

import argparse
import itertools
import json
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from pathlib import Path
from typing import Any

import numpy as np

from discovery.loop.criterion_lang import holds_condition
from discovery.terms import formula
from experiments.linear_id_nontrivial.set_check import (
    Sizes,
    bind_sets,
    members,
    valid,
)
from linear_id.admg import ADMG

WIDTH = 8  # Bits per node in the code of a DAG.
BATCH = 20_000
TOLERANCE = 1e-9
Array = np.ndarray


def _check_size(n: int) -> None:
    if n > WIDTH:
        raise ValueError(
            f"The graph encoding supports at most {WIDTH} nodes, including hidden nodes."
        )


def bit(parent: int, child: int) -> int:
    return 1 << (parent * WIDTH + child)


@lru_cache(maxsize=1)
def all_dags(n: int) -> Array:
    """The adjacency codes of all DAGs over ``n`` ordered nodes."""
    _check_size(n)
    pairs = list(itertools.combinations(range(n), 2))
    chosen = (np.arange(2 ** len(pairs))[:, None] >> np.arange(len(pairs))) & 1
    found = np.zeros(0, dtype=np.int64)
    orders = list(itertools.permutations(range(n)))
    for start in range(0, len(orders), 60):
        codes = [
            chosen @ np.array([bit(order[i], order[j]) for i, j in pairs])
            for order in orders[start : start + 60]
        ]
        found = np.unique(np.concatenate([found, *codes]))
    return found


def random_dags(n: int, count: int, seed: int) -> Array:
    """Different random DAGs, most of them sparse."""
    rng = np.random.default_rng(seed)
    _check_size(n)
    pairs = list(itertools.combinations(range(n), 2))
    order = rng.permuted(np.tile(np.arange(n), (count, 1)), axis=1)
    density = rng.uniform(0.1, 0.5, count)
    codes = np.zeros(count, dtype=np.int64)
    for i, j in pairs:
        edge = np.int64(1) << (order[:, i] * WIDTH + order[:, j])
        codes |= np.where(rng.random(count) < density, edge, 0)
    return np.unique(codes)


def renamed(codes: Array, order: tuple[int, ...]) -> Array:
    n = len(order)
    out = np.zeros_like(codes)
    for i, j in itertools.permutations(range(n), 2):
        out |= np.where(codes & bit(i, j), bit(order[i], order[j]), 0)
    return out


def classes(sizes: Sizes) -> Array:
    """One DAG per class of renamings within the two sets."""
    n = 2 + sum(sizes)
    codes = all_dags(n)
    a = range(2, 2 + sizes[0])
    b = range(2 + sizes[0], n)
    least = codes
    for p in itertools.permutations(a):
        for q in itertools.permutations(b):
            least = np.minimum(least, renamed(codes, (0, 1, *p, *q)))
    return np.asarray(codes[least == codes])


def with_hidden(codes: Array, n: int, hidden: int, edges: int) -> Array:
    """The DAGs over ``n`` nodes with ``hidden`` more nodes, each without
    parents and with at least two children: every pattern of confounding.
    Only DAGs with at most ``edges`` edges are returned."""
    _check_size(n + hidden)
    size = np.fromiter(
        (int(code).bit_count() for code in codes), dtype=np.uint8
    )
    above = [
        sum(bit(0, v) for v in children)
        for size in range(2, n + 1)
        for children in itertools.combinations(range(n), size)
    ]
    out = [
        codes[size <= edges - sum(c.bit_count() for c in chosen)]
        + sum(c << ((n + i) * WIDTH) for i, c in enumerate(chosen))
        for chosen in itertools.combinations(above, hidden)
    ]
    return np.concatenate(out)


def tables(seed: int, n: int) -> Array:
    """``P(v = x_v | parents)`` at every state ``x``, for every node ``v``
    and every set of parents, as an array ``[v, parents, x]``."""
    rng = np.random.default_rng(seed)
    states = (np.arange(2**n)[:, None] >> np.arange(n)[::-1]) & 1
    out = np.ones((n, 2**n, 2**n))
    for v in range(n):
        for mask in range(2**n):
            rows = (states * ((mask >> np.arange(n)) & 1)) @ (
                1 << np.arange(n)
            )
            one = rng.uniform(0.15, 0.85, 2**n)[rows]
            out[v, mask] = np.where(states[:, v] == 1, one, 1 - one)
    return out


def _axes(names: list[str], nodes: tuple[str, ...]) -> tuple[int, ...]:
    return tuple(1 + nodes.index(v) for v in names)


def evaluate(
    data: dict[str, Any], joint: Array, nodes: tuple[str, ...]
) -> Array:
    """The value of a formula at every state, with the graphs first."""
    kind = data["type"]
    if kind == "prob":
        given = set(data["given"])
        used = given | set(data["target"])
        top = joint.sum(
            axis=_axes([v for v in nodes if v not in used], nodes),
            keepdims=True,
        )
        rest = _axes([v for v in nodes if v in used - given], nodes)
        return np.asarray(top / top.sum(axis=rest, keepdims=True))
    if kind == "product":
        value = np.ones([1] * joint.ndim)
        for factor in data["factors"]:
            value = value * evaluate(factor, joint, nodes)
        return value
    if kind == "sum":
        body = evaluate(data["body"], joint, nodes)
        axes = _axes(data["over"], nodes)
        shape = [2 if i in axes else m for i, m in enumerate(body.shape)]
        return np.asarray(
            np.broadcast_to(body, shape).sum(axis=axes, keepdims=True)
        )
    if kind == "ratio":
        top = evaluate(data["numerator"], joint, nodes)
        return np.asarray(top / evaluate(data["denominator"], joint, nodes))
    raise ValueError(f"unknown expression type {kind!r}")


def agrees(
    expr: dict[str, Any], codes: Array, nodes: tuple[str, ...], cpts: Array
) -> Array:
    """Whether the formula equals the effect on a model of each DAG."""
    n = len(nodes)
    masks = [
        sum(((codes >> (u * WIDTH + v)) & 1) << u for u in range(n))
        for v in range(n)
    ]
    shape = (len(codes), *[2] * n)
    factors = [cpts[v][masks[v]].reshape(shape) for v in range(n)]
    others = np.prod(factors[1:], axis=0)
    summed = tuple(range(3, 1 + n))
    effect = others.sum(axis=summed, keepdims=True)
    value = evaluate(expr, others * factors[0], nodes)
    gap = np.abs(value - effect).reshape(len(codes), -1).max(axis=1)
    return np.asarray(gap < TOLERANCE)


def key(code: int, nodes: tuple[str, ...]) -> str:
    n = len(nodes)
    edges = sorted(
        (nodes[i], nodes[j])
        for i, j in itertools.permutations(range(n), 2)
        if code & bit(i, j)
    )
    return ",".join(f"{u}>{v}" for u, v in edges) + "|"


def _compare(
    task: tuple[dict[str, Any], Sizes, Array, bool, int],
) -> tuple[int, list[str], list[str], int]:
    data, sizes, codes, wrong_too, hidden = task
    sets = members(sizes)
    unseen = [f"U{i + 1}" for i in range(hidden)]
    nodes = ("T", "Y", *sets["A"], *sets["B"], *unseen)
    count = len(data["drops"])
    expr = bind_sets(formula(data["term"]), dict(list(sets.items())[:count]))
    binding = {"t": ("T",), "y": ("Y",), "a": sets["A"]}
    if count == 2:
        binding["b"] = sets["B"]
    good = agrees(expr.to_dict(), codes, nodes, _tables(0, len(nodes)))
    if good.any():
        good[good] = agrees(
            expr.to_dict(), codes[good], nodes, _tables(1, len(nodes))
        )
    missed: list[str] = []
    wrong: list[str] = []
    undecided = 0
    for code, ok in zip(codes.tolist(), good.tolist(), strict=True):
        if not ok and not wrong_too:
            continue
        parents = {
            v: frozenset(u for i, u in enumerate(nodes) if code & bit(i, j))
            for j, v in enumerate(nodes)
        }
        if holds_condition(data, parents, binding) == ok:
            continue
        name = key(code, nodes)
        exact = valid(expr, ADMG.from_key(nodes, name))
        if exact != ok:
            undecided += 1
        else:
            (missed if ok else wrong).append(name)
    return int(good.sum()), missed, wrong, undecided


@lru_cache(maxsize=2)
def _tables(seed: int, n: int) -> Array:
    return tables(seed, n)


def main() -> int:
    parser = argparse.ArgumentParser(prog="set_exhaustive")
    parser.add_argument("exact", type=Path, nargs="+")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--sizes", nargs="+", default=["2,2"])
    parser.add_argument("--wrong", action="store_true")
    parser.add_argument("--sample", type=int, default=0)
    parser.add_argument("--hidden", type=int, default=0)
    parser.add_argument("--edges", type=int, default=64)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    failed = False
    with ProcessPoolExecutor(args.jobs) as pool:
        for text in args.sizes:
            a, b = (int(x) for x in text.split(","))
            _check_size(2 + a + b + args.hidden)
            codes = (
                random_dags(2 + a + b + args.hidden, args.sample, args.seed)
                if args.sample
                else with_hidden(
                    classes((a, b)), 2 + a + b, args.hidden, args.edges
                )
            )
            for path in args.exact:
                data = json.loads(path.read_text())
                tasks = [
                    (
                        data,
                        (a, b),
                        codes[i : i + BATCH],
                        args.wrong,
                        args.hidden,
                    )
                    for i in range(0, len(codes), BATCH)
                ]
                rows = list(pool.map(_compare, tasks))
                report = {
                    "graphs": len(codes),
                    "valid": sum(r[0] for r in rows),
                    "missed": [k for r in rows for k in r[1]],
                    "wrong": [k for r in rows for k in r[2]],
                    "numerical_errors": sum(r[3] for r in rows),
                    "wrong_tested": args.wrong,
                }
                kind = f"sample{args.seed}" if args.sample else "all"
                name = f"{path.stem.removeprefix('exact_')}_{a}{b}"
                name += f"h{args.hidden}" if args.hidden else ""
                (args.out / f"{kind}_{name}.json").write_text(
                    json.dumps(report, indent=1)
                )
                bad = report["missed"], report["wrong"]
                failed |= bool(bad[0] or bad[1])
                print(
                    f"{name}: graphs {len(codes)} valid {report['valid']} "
                    f"missed {len(bad[0])} wrong {len(bad[1])} numerical "
                    f"errors {report['numerical_errors']}",
                    sorted(bad[0], key=len)[:3],
                    flush=True,
                )
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
