"""Tests of the positivity requirements."""

from __future__ import annotations

import itertools
from collections.abc import Mapping
from fractions import Fraction
from typing import Any

import numpy as np
from id_formulas.expressions import (
    Expr,
    Prob,
    Product,
    Ratio,
    Sum,
    from_dict,
)

from experiments.linear_id_nontrivial import positivity as pos

Term = dict[str, Any]


def _p(target: str, given: str = "") -> Term:
    return {"type": "prob", "target": [target], "given": list(given)}


def _sum(over: str, *factors: Term) -> Term:
    body: Term = {"type": "product", "factors": list(factors)}
    return {"type": "sum", "over": list(over), "body": body}


SHAPE19 = _sum(
    "AB", _p("A", "BT"), _p("B"), _sum("T", _p("T", "B"), _p("Y", "AT"))
)
_Q = (_p("B"), _p("T", "AB"), _p("Y", "ABT"))
SHAPE28 = _sum(
    "A",
    _p("A", "T"),
    {
        "type": "ratio",
        "numerator": _sum("B", *_Q),
        "denominator": _sum("BY", *_Q),
    },
)


def direct(
    expr: Expr, law: Mapping[tuple[int, ...], Fraction], env: dict[str, int]
) -> Fraction | None:
    """The value by direct recursion; ``None`` if undefined, and an
    undefined factor times a zero is zero."""

    def prob(names: frozenset[str]) -> Fraction:
        return sum(
            (
                p
                for x, p in law.items()
                if all(x[pos.NODES.index(v)] == env[v] for v in names)
            ),
            Fraction(0),
        )

    if isinstance(expr, Prob):
        given = prob(expr.given)
        return prob(expr.given | expr.target) / given if given else None
    if isinstance(expr, Product):
        values = [direct(f, law, env) for f in expr.factors]
        if any(v == 0 for v in values if v is not None):
            return Fraction(0)
        out = Fraction(1)
        for v in values:
            if v is None:
                return None
            out *= v
        return out
    if isinstance(expr, Sum):
        over = sorted(expr.over)
        total = Fraction(0)
        for x in itertools.product((0, 1), repeat=len(over)):
            value = direct(
                expr.body, law, env | dict(zip(over, x, strict=True))
            )
            if value is None:
                return None
            total += value
        return total
    assert isinstance(expr, Ratio)
    top = direct(expr.numerator, law, env)
    low = direct(expr.denominator, law, env)
    return top / low if top is not None and low else None


def disagreements(expr: Expr, seed: int, n: int) -> tuple[int, int]:
    """Laws on which :func:`positivity.evaluate` and :func:`direct` differ,
    and laws with a treatment value where the formula is undefined."""
    rng = np.random.default_rng(seed)
    patterns = pos.random_patterns(rng, n, 2)
    weights = patterns * rng.integers(1, 9, patterns.shape)
    value, _, ok = pos.evaluate(expr, weights.astype(float))
    shape = (*weights.shape[:3], 1, 1)
    value, ok = np.broadcast_to(value, shape), np.broadcast_to(ok, shape)
    wrong = undefined = 0
    for i, w in enumerate(weights):
        total = int(w.sum())
        law = {x: Fraction(int(w[x]), total) for x in np.ndindex(w.shape)}
        for t, y in itertools.product((0, 1), repeat=2):
            exact = direct(expr, law, {"T": t, "Y": y})
            undefined += exact is None
            wrong += (exact is not None) != bool(ok[i, t, y, 0, 0])
            if exact is not None:
                wrong += abs(float(exact) - value[i, t, y, 0, 0]) > 1e-9
    return wrong, undefined


def test_checker_agrees_with_direct_evaluation() -> None:
    for term in (SHAPE19, SHAPE28):
        wrong, undefined = disagreements(from_dict(term), 1, 150)
        assert wrong == 0 and undefined > 0


def test_rules_are_exact_and_not_redundant() -> None:
    laws = pos.binary_patterns()
    for index, term in ((19, SHAPE19), (28, SHAPE28)):
        truth = pos.defined(from_dict(term), laws)
        assert (pos.required(pos.RULES[index], laws) == truth).all()
        for other in pos.weaker_forms(pos.RULES[index]):
            assert (pos.required(other, laws) != truth).any()


def test_wrong_rule_is_rejected() -> None:
    laws = pos.binary_patterns()
    truth = pos.defined(from_dict(SHAPE19), laws)
    assert (pos.required(pos.RULES[21], laws) != truth).any()
    assert (pos.required(pos.RULES[28], laws) != truth).any()


def test_defined_formula_is_correct_only_on_valid_graphs() -> None:
    expr = from_dict(SHAPE19)

    def check(key: str) -> dict[str, Any]:
        return pos.zero_test(expr, [key], 300, 0)

    front_door = check("A>Y,T>A|T-Y")
    assert front_door["defined_with_zeros"] > 0 and front_door["wrong"] == 0
    direct_edge = check("T>Y|")
    assert direct_edge["wrong"] > 0
    assert direct_edge["example"]["graph"] == "T>Y|"


def test_every_rule_has_words() -> None:
    for rules in pos.RULES.values():
        assert all(rule in pos.WORDS for rule in rules)
