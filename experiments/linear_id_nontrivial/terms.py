"""Factorization terms as data, and their shapes over ``{T, Y, A, B}``.

A factorization term is ``sum_S prod_{V in S + {Y}} P(V | C_V)``. Its shape
renames the summed variables to ``A`` and ``B`` (in the order that gives the
smallest rendering), so the same shape can be compared across graphs.
"""

from __future__ import annotations

import itertools
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from id_formulas.expressions import (
    Expr,
    Prob,
    Product,
    Sum,
    from_dict,
    marginalize,
    product,
    render,
)

ROLES = ("A", "B")


@dataclass(frozen=True)
class Term:
    """A factorization term.

    :param summed: The summed variables ``S``.
    :param factors: ``(V, C_V)`` for ``V`` in ``S + {Y}``.
    """

    summed: tuple[str, ...]
    factors: tuple[tuple[str, tuple[str, ...]], ...]

    def expr(self) -> Expr:
        return marginalize(
            self.summed,
            product([Prob({v}, set(c)) for v, c in self.factors]),
        )

    def to_json(self) -> dict[str, object]:
        return {
            "summed": list(self.summed),
            "factors": [[v, list(c)] for v, c in self.factors],
        }

    @staticmethod
    def from_json(data: Mapping[str, object]) -> Term:
        raw_summed: Any = data["summed"]
        raw_factors: Any = data["factors"]
        summed = tuple(str(v) for v in raw_summed)
        factors = tuple(
            (str(v), tuple(str(u) for u in c)) for v, c in raw_factors
        )
        return Term(summed, factors)

    def renamed(self, mapping: Mapping[str, str]) -> Term:
        def name(v: str) -> str:
            return mapping.get(v, v)

        return Term(
            tuple(sorted(name(v) for v in self.summed)),
            tuple(
                sorted(
                    (name(v), tuple(sorted(name(u) for u in c)))
                    for v, c in self.factors
                )
            ),
        )


def as_term(expr: Expr) -> Term | None:
    """Return the term of a factorization expression, else ``None``."""
    summed: tuple[str, ...] = ()
    body = expr
    if isinstance(body, Sum):
        summed = tuple(sorted(body.over))
        body = body.body
    factors = body.factors if isinstance(body, Product) else (body,)
    out = []
    for factor in factors:
        if not isinstance(factor, Prob) or len(factor.target) != 1:
            return None
        (v,) = tuple(factor.target)
        out.append((v, tuple(sorted(factor.given))))
    return Term(summed, tuple(sorted(out)))


def shape(term: Term) -> tuple[str, dict[str, str]]:
    """Return the shape's rendering and the binding ``role -> variable``."""
    best: tuple[str, dict[str, str]] | None = None
    for order in itertools.permutations(term.summed):
        mapping = dict(zip(order, ROLES, strict=False))
        text = render(term.renamed(mapping).expr())
        if best is None or text < best[0]:
            best = (text, {r: v for v, r in mapping.items()})
    assert best is not None
    return best


def roles_term(term: Term) -> tuple[Term, dict[str, str]]:
    """Return the shape as a term over ``{T, Y, A, B}`` and the binding."""
    _, binding = shape(term)
    inverse = {v: r for r, v in binding.items()}
    return term.renamed(inverse), binding


def bind(shape_term: Term, binding: Mapping[str, str]) -> Term:
    """Instantiate a shape term with a binding ``role -> variable``."""
    return shape_term.renamed(binding)


def variables(term: Term) -> Sequence[str]:
    found = {v for v, _ in term.factors}
    for _, c in term.factors:
        found |= set(c)
    return sorted(found | set(term.summed))


def formula(data: Mapping[str, Any]) -> Expr:
    """The formula of a stored shape or class member: a factorization
    :class:`Term` (``summed``, ``factors``), or any expression as written
    by ``Expr.to_dict`` (``type``)."""
    if "type" in data:
        return from_dict(dict(data))
    return Term.from_json(data).expr()


def summed_roles(data: Mapping[str, Any]) -> list[str]:
    """The summed variables of a stored formula other than the treatment
    ``T`` and the outcome ``Y``, sorted."""
    return sorted(formula(data).bound_variables() - {"T", "Y"})
