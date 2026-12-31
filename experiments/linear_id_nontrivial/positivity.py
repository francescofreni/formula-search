"""Positivity requirements of the characterized formulas.

A formula is *defined* on a distribution, for a treatment value ``t`` and
every ``y``, if every conditional ``P(v | c)`` that it uses with a nonzero
weight has ``P(c) > 0`` and no ratio has a zero denominator; an undefined
factor times a zero is zero. :data:`RULES` states this exactly for each
shape as implications between events of positive probability.

On a graph where the formula is valid for strictly positive models, it also
equals the effect on every model with zeros on which it is defined. Such a
model is the limit of strictly positive models on the same graph (mix each
mechanism with a uniform one). On those the formula equals the effect,
which is continuous. Every conditional and every normalized ratio lies in
``[0, 1]``, so a product with a factor that tends to zero tends to zero,
and the remaining terms are continuous where the formula is defined.

The command checks the rules against the definition on every zero pattern
of a binary distribution and on random three-valued ones, checks that no
rule and no premise is redundant, and compares the formula with the effect
on random models with zeros: on the maximal valid graphs of the exact
table, and as a control on its minimal invalid graphs, where differences
must appear.
"""

from __future__ import annotations

import argparse
import json
import os
from collections.abc import Sequence
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

import numpy as np
from id_formulas.expressions import Expr, Prob, Product, Ratio, Sum, from_dict

from experiments._runner.storage import read_json, write_json
from experiments.discovery_loop.tables import maximal_graphs
from experiments.discovery_loop.tables import table as validity_table

NODES = ("T", "Y", "A", "B")

# (premises, conclusion): for all values, if every premise has positive
# probability, so has the conclusion. ``t`` is the treatment value of
# interest and ``s`` the summed copy t'.
Rule = tuple[tuple[str, ...], str]
_T: Rule = ((), "t")
_BT: Rule = (("b",), "bt")
_AT: Rule = (("a",), "at")
_AB: Rule = (("a", "b"), "ab")
_AT_B: Rule = (("at", "b"), "ab")
_AT_S: Rule = (("at", "s"), "as")

RULES: dict[int, tuple[Rule, ...]] = {
    15: (_T, (("abt", "as"), "abs")),
    17: (_T, (("abt", "s"), "abs")),
    18: (_BT, (("abt", "bs"), "abs")),
    19: (_BT, (("abt", "bs"), "as")),
    20: (_BT, (("abt", "s"), "abs")),
    21: (_BT, (("abt", "s"), "as")),
    22: (_T, (("at", "bt", "as"), "abs")),
    23: (_T, (("at", "bt", "s"), "abs")),
    24: (_T, _AT_S, (("at", "ab"), "abt")),
    25: (_T, _AT_S, (("at", "ab"), "bt")),
    26: (_T, _AB),
    27: (_T, _AB),
    28: (_T, _AT_B),
    29: (_T, _AT_B),
    30: (_AT, (("ab", "by"), "aby")),
    31: (_AT, (("ab", "bt"), "abt")),
    32: (_AT, _AB),
    33: (_AT, _AB),
    34: (_AT, _AB),
}

WORDS: dict[Rule, str] = {
    _T: "t occurs",
    _BT: "every value of B that occurs also occurs with t",
    _AT: "every value of A that occurs also occurs with t",
    _AB: "every value of A occurs with every value of B",
    _AT_B: "every value of A seen with t occurs with every value of B",
    _AT_S: "every value of A seen with t occurs with every treatment",
    (("abt", "as"), "abs"): "if (a, b) is seen with t, and a with "
    "treatment t', then (a, b) is seen with t'",
    (("abt", "s"), "abs"): "every (a, b) seen with t is seen with every "
    "treatment",
    (("abt", "bs"), "abs"): "if (a, b) is seen with t, and b with "
    "treatment t', then (a, b) is seen with t'",
    (("abt", "bs"), "as"): "if (a, b) is seen with t, and b with "
    "treatment t', then a is seen with t'",
    (("abt", "s"), "as"): "every value of A seen with t occurs with every "
    "treatment",
    (("at", "bt", "as"), "abs"): "if a and b are each seen with t, and a "
    "with treatment t', then (a, b) is seen with t'",
    (("at", "bt", "s"), "abs"): "if a and b are each seen with t, then "
    "(a, b) is seen with every treatment",
    (("at", "ab"), "abt"): "if a is seen with t and with b, then (a, b) is "
    "seen with t",
    (("at", "ab"), "bt"): "if a is seen with t and with b, then b is seen "
    "with t",
    (("ab", "by"), "aby"): "if b is seen with a and with outcome y, then "
    "(a, b) is seen with y",
    (("ab", "bt"), "abt"): "if b is seen with a and with t, then (a, b) is "
    "seen with t",
}


# --- The definition --------------------------------------------------------


def _marginal(law: np.ndarray, names: frozenset[str]) -> np.ndarray:
    axes = tuple(i + 1 for i, v in enumerate(NODES) if v not in names)
    return np.asarray(law.sum(axis=axes, keepdims=True))


def evaluate(
    expr: Expr, law: np.ndarray
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Value, whether it is positive, and whether it is defined.

    ``law`` has the axes ``(batch, T, Y, A, B)``; the results broadcast
    against it. The value is 0 where the formula is not defined.
    """
    if isinstance(expr, Prob):
        given = _marginal(law, expr.given)
        joint = _marginal(law, expr.target | expr.given)
        defined = given > 0
        value = np.divide(
            joint, given, out=np.zeros(joint.shape), where=joint > 0
        )
        return value, joint > 0, defined
    if isinstance(expr, Product):
        parts = [evaluate(f, law) for f in expr.factors]
        zero: Any = False
        defined_all: Any = True
        out: Any = 1.0
        positive: Any = True
        for value, pos, defined in parts:
            zero = zero | (defined & ~pos)
            defined_all = defined_all & defined
            out = out * value
            positive = positive & pos
        return (
            np.asarray(out),
            np.asarray(positive & defined_all),
            np.asarray(zero | defined_all),
        )
    if isinstance(expr, Sum):
        axes = tuple(NODES.index(v) + 1 for v in expr.over)
        shape = [1] * 5
        for i in axes:
            shape[i] = law.shape[i]
        value, pos, known = (
            np.broadcast_to(x, np.broadcast_shapes(x.shape, tuple(shape)))
            for x in evaluate(expr.body, law)
        )
        ok = np.asarray(known.all(axis=axes, keepdims=True))
        total = value.sum(axis=axes, keepdims=True) * ok
        some = np.asarray(pos.any(axis=axes, keepdims=True))
        return total, np.asarray(ok & some), ok
    if isinstance(expr, Ratio):
        top, top_pos, top_ok = evaluate(expr.numerator, law)
        low, low_pos, low_ok = evaluate(expr.denominator, law)
        ok = top_ok & low_ok & low_pos
        value = np.where(ok, top, 0.0) / np.where(ok, low, 1.0)
        return value, np.asarray(ok & top_pos), np.asarray(ok)
    raise TypeError(f"Unknown expression {expr!r}.")


def defined(expr: Expr, law: np.ndarray) -> np.ndarray:
    """``(batch, t)``: whether the formula is defined for every ``y``."""
    ok = evaluate(expr, law)[2]
    full = np.broadcast_to(ok, (*law.shape[:3], 1, 1))
    every = np.asarray(full.all(axis=2))
    return np.asarray(every[..., 0, 0])


# --- The rules -------------------------------------------------------------

_AXES = "tsyab"


def _event(law: np.ndarray, event: str) -> np.ndarray:
    """Whether ``P(event) > 0``, with the axes ``(batch, t, s, y, a, b)``."""
    names = frozenset("T" if v == "s" else v.upper() for v in event)
    marginal = _marginal(law, names) > 0
    return np.expand_dims(marginal, 1 if "s" in event else 2)


def required(rules: Sequence[Rule], law: np.ndarray) -> np.ndarray:
    """``(batch, t)``: whether every rule holds."""
    n, k = law.shape[:2]
    out = np.ones((n, k), dtype=bool)
    for premises, conclusion in rules:
        holds = _event(law, conclusion)
        for premise in premises:
            holds = holds | ~_event(law, premise)
        full = np.broadcast_to(holds, (n, k, *holds.shape[2:]))
        out &= full.all(axis=(2, 3, 4, 5))
    return out


def _p(event: str) -> str:
    order = [v for v in "abyts" if v in event]
    return "P(" + ", ".join("t'" if v == "s" else v for v in order) + ")"


def render_rules(rules: Sequence[Rule]) -> str:
    """The rules in symbols."""
    parts = []
    for premises, conclusion in rules:
        text = f"{_p(conclusion)} > 0"
        if premises:
            text = f"{', '.join(map(_p, premises))} > 0 ⇒ {text}"
        parts.append(text)
    return "; ".join(parts)


# --- Checks ----------------------------------------------------------------


def binary_patterns() -> np.ndarray:
    """Every nonempty support of a binary distribution, as 0/1 weights."""
    codes = np.arange(1, 1 << 16)[:, None]
    return ((codes >> np.arange(16)) & 1).reshape(-1, 2, 2, 2, 2)


def random_patterns(
    rng: np.random.Generator, n: int, levels: int
) -> np.ndarray:
    """Random supports: a random set of cells within a random union of
    boxes, so that marginal events of probability zero occur."""
    shape = (n, *([levels] * 4))
    support = np.zeros(shape, dtype=bool)
    for _ in range(3):
        box = np.ones(shape, dtype=bool)
        for axis in range(4):
            keep = rng.random((n, levels)) < rng.uniform(0.4, 1, (n, 1))
            view = [n, 1, 1, 1, 1]
            view[axis + 1] = levels
            box &= keep.reshape(view)
        support |= box
    dense = rng.random((n, 1, 1, 1, 1)) ** 0.2
    support &= rng.random(shape) < np.where(
        rng.random((n, 1, 1, 1, 1)) < 0.5, 1.0, dense
    )
    return support[support.any(axis=(1, 2, 3, 4))].astype(int)


def _cpts(
    rng: np.random.Generator, n: int, size: int, parents: int, states: int
) -> np.ndarray:
    """``(n, states**parents..., size)`` random CPTs with random zeros."""
    shape = (n, *([states] * parents), size)
    weights = rng.uniform(0.1, 1, shape)
    zero = rng.choice([0.0, 0.15, 0.3, 0.5], (n, *([1] * (parents + 1))))
    keep = rng.random(shape) >= zero
    keep |= np.arange(size) == rng.integers(size, size=(*shape[:-1], 1))
    weights = weights * keep
    return np.asarray(weights / weights.sum(axis=-1, keepdims=True))


def random_laws(
    key: str, rng: np.random.Generator, n: int
) -> tuple[np.ndarray, np.ndarray]:
    """The observational laws and the effects ``P(y | do t)`` (axes
    ``(batch, t, y)``) of ``n`` random binary models with zeros on the
    graph ``key``, one binary hidden cause per bidirected edge."""
    directed, bidirected = (
        [e for e in part.split(",") if e] for part in key.split("|")
    )
    hidden = [f"U{i}" for i in range(len(bidirected))]
    parents: dict[str, list[str]] = {v: [] for v in (*NODES, *hidden)}
    for edge in directed:
        tail, head = edge.split(">")
        parents[head].append(tail)
    for name, edge in zip(hidden, bidirected, strict=True):
        for v in edge.split("-"):
            parents[v].append(name)
    names = [*NODES, *hidden]
    index = {v: i + 1 for i, v in enumerate(names)}
    joint: Any = np.ones([n] + [2] * len(names))
    cut = joint
    for v in names:
        cpt = _cpts(rng, n, 2, len(parents[v]), 2)
        axes = [0, *(index[p] for p in parents[v]), index[v]]
        order = np.argsort(axes)
        shape = [1] * (len(names) + 1)
        for axis in axes:
            shape[axis] = n if axis == 0 else 2
        factor = cpt.transpose(order).reshape(shape)
        joint = joint * factor
        if v != "T":
            cut = cut * factor
    rest = tuple(range(5, len(names) + 1))
    law = joint.sum(axis=rest)
    effect = cut.sum(axis=(3, 4, *rest))
    return law, effect


def zero_test(
    expr: Expr, graphs: Sequence[str], models: int, seed: int
) -> dict[str, Any]:
    """Compare the formula with the effect on models with zeros, wherever
    the formula is defined."""
    rng = np.random.default_rng(seed)
    out: dict[str, Any] = {
        "graphs": len(graphs),
        "laws_with_zeros": 0,
        "defined_with_zeros": 0,
        "wrong": 0,
        "wrong_graphs": [],
        "example": None,
    }
    for key in graphs:
        law, effect = random_laws(key, rng, models)
        zeros = (law == 0).any(axis=(1, 2, 3, 4))
        value = np.broadcast_to(evaluate(expr, law)[0], (models, 2, 2, 1, 1))[
            ..., 0, 0
        ]
        ok = defined(expr, law) & zeros[:, None]
        gap = np.abs(value - effect).max(axis=2)
        wrong = ok & (gap > 1e-6)
        out["laws_with_zeros"] += int(zeros.sum())
        out["defined_with_zeros"] += int(ok.sum())
        out["wrong"] += int(wrong.sum())
        if wrong.any():
            out["wrong_graphs"].append(key)
            if out["example"] is None:
                i, t = np.unravel_index(int((gap * wrong).argmax()), gap.shape)
                out["example"] = {
                    "graph": key,
                    "t": int(t),
                    "law": law[i].tolist(),
                    "formula": value[i, t].tolist(),
                    "effect": effect[i, t].tolist(),
                }
    return out


def weaker_forms(rules: Sequence[Rule]) -> list[tuple[Rule, ...]]:
    """The rules without one rule, and with one premise removed."""
    out = [(*rules[:i], *rules[i + 1 :]) for i in range(len(rules))]
    for i, (premises, conclusion) in enumerate(rules):
        for j in range(len(premises)):
            rule = ((*premises[:j], *premises[j + 1 :]), conclusion)
            out.append((*rules[:i], rule, *rules[i + 1 :]))
    return out


def check(args: tuple[int, str, int, int]) -> dict[str, Any]:
    """All checks for one shape."""
    index, tables, models, seed = args
    table = json.loads(Path(tables, f"table_{index:02d}.json").read_text())
    expr = from_dict(table["term"])
    rules = RULES[index]
    binary = binary_patterns()
    truth = defined(expr, binary)
    rng = np.random.default_rng(seed + index)
    ternary = random_patterns(rng, 20000, 3)
    truth3 = defined(expr, ternary)
    redundant = [
        render_rules(other)
        for other in weaker_forms(rules)
        if (required(other, binary) == truth).all()
    ]
    return {
        "index": index,
        "shape": table["shape"],
        "requirement": render_rules(rules),
        "words": "; ".join(WORDS[rule] for rule in rules),
        "binary_defined": int(truth.sum()),
        "binary_total": int(truth.size),
        "binary_wrong": int((required(rules, binary) != truth).sum()),
        "ternary_defined": int(truth3.sum()),
        "ternary_total": int(truth3.size),
        "ternary_wrong": int((required(rules, ternary) != truth3).sum()),
        "redundant_rules": redundant,
        "zeros": zero_test(
            expr, maximal_graphs(table["table"]), models, seed + index
        ),
        "control": zero_test(
            expr, table["minimal_invalid"], max(models // 10, 20), seed + index
        ),
    }


def _markdown(results: Sequence[dict[str, Any]]) -> str:
    def cell(text: str) -> str:
        return text.replace("|", "\\|")

    lines = [
        "# Positivity requirements of the characterized formulas",
        "",
        "Exact requirement for the formula to be defined at the treatment "
        "value t and every y. A rule `P(c) > 0 ⇒ P(d) > 0` holds for all "
        "values of the other variables; t' is the summed copy of the "
        "treatment. The last column counts pairs of a random model with "
        "zeros and a value t on which the formula is defined, and how many "
        "of them give a wrong effect, over the largest valid graphs.",
        "",
        "| Shape | Formula | Requirement | In words | Defined with zeros, "
        "wrong |",
        "|---|---|---|---|---|",
    ]
    for r in results:
        z = r["zeros"]
        lines.append(
            f"| {r['index']} | {cell(r['shape'])} | "
            f"{cell(r['requirement'])} | {r['words']} | "
            f"{z['defined_with_zeros']}, {z['wrong']} |"
        )
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(prog="positivity")
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--tables", type=Path)
    source.add_argument(
        "--library",
        type=Path,
        help="Build the paper tables from the scalar archive",
    )
    parser.add_argument(
        "--shapes", type=int, nargs="+", choices=RULES, default=list(RULES)
    )
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--models", type=int, default=2000)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--workers", type=int, default=os.cpu_count())
    args = parser.parse_args()
    if args.library:
        args.tables = args.out / "tables"
        args.tables.mkdir(parents=True, exist_ok=True)
        for index in args.shapes:
            record = read_json(
                args.library / f"discovered_shape{index:02d}.json"
            )
            data = validity_table(
                {"shape": record["name"], "term": record["term"]}
            )
            write_json(args.tables / f"table_{index:02d}.json", data)
    jobs = [(i, str(args.tables), args.models, args.seed) for i in args.shapes]
    with ProcessPoolExecutor(args.workers) as pool:
        results = list(pool.map(check, jobs))
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "positivity.json").write_text(
        json.dumps(results, indent=1) + "\n"
    )
    (args.out / "positivity.md").write_text(_markdown(results))
    for r in results:
        z, c = r["zeros"], r["control"]
        print(
            f"{r['index']} {r['requirement']} | binary wrong "
            f"{r['binary_wrong']} defined {r['binary_defined']}/"
            f"{r['binary_total']} | ternary wrong {r['ternary_wrong']} "
            f"defined {r['ternary_defined']}/{r['ternary_total']} | "
            f"redundant {r['redundant_rules']} | zeros: graphs "
            f"{z['graphs']} defined {z['defined_with_zeros']} wrong "
            f"{z['wrong']} | control: wrong {c['wrong']} of "
            f"{c['defined_with_zeros']} on {len(c['wrong_graphs'])}/"
            f"{c['graphs']} graphs"
        )


if __name__ == "__main__":
    main()
