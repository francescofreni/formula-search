"""Translate ``id_formulas`` queries and formulas into hiprof's grammar.

The library writes ``P(target | given)`` factors with products whose factors
are sorted by name. Hiprof reads sequential products, where every factor's
inputs are inputs of the product or outputs of earlier factors. The
translation therefore reorders factors, and otherwise keeps the expression
as it is: it does not use the simplifying constructors of
:mod:`formula_search.expression`, which could merge distinct formulas.
"""

from __future__ import annotations

from collections.abc import Iterable

from id_formulas import DAG
from id_formulas import expressions as lib

from formula_search.baselines.library import _kernel
from formula_search.expression import (
    Expression,
    Product,
    Sum,
    render,
    render_query,
)


def _ordered(expr: Expression) -> Expression:
    if isinstance(expr, Product):
        return Product(_sequential(_ordered(f) for f in expr.factors))
    if isinstance(expr, Sum):
        return Sum(expr.variables, _ordered(expr.body))
    return expr


def _sequential(factors: Iterable[Expression]) -> tuple[Expression, ...]:
    """Order factors so that each one only reads available variables.

    Among the factors that can come next, the earliest in the library's
    order is taken, so the result is deterministic.
    """
    pending = list(factors)
    outputs = frozenset().union(*(f.outputs for f in pending))
    available = frozenset().union(*(f.inputs for f in pending)) - outputs
    ordered: list[Expression] = []
    while pending:
        index = next(
            (i for i, f in enumerate(pending) if f.inputs <= available),
            None,
        )
        if index is None:
            raise ValueError(f"Factors have no sequential order: {pending}")
        factor = pending.pop(index)
        ordered.append(factor)
        available |= factor.outputs
    return tuple(ordered)


def formula_string(expr: lib.Expr, treatment: str) -> str:
    """Write a library formula in hiprof's syntax.

    The treatment is reserved, so a sum that re-binds it, as in the
    front-door formula, writes the bound copy as ``T'``.
    """
    return render(_ordered(_kernel(expr)), reserved=(treatment,))


def target_string(treatment: str, outcome: str) -> str:
    """Write the query ``p(Y | do(T))``."""
    return render_query(frozenset({outcome}), frozenset({treatment}))


def graph_string(dag: DAG) -> str:
    """Write a DAG as the ``"A -> B; ..."`` text that ``ADMG.parse`` reads."""
    edges = sorted(dag.edges)
    if not edges:
        raise ValueError("The graph needs at least one edge")
    return "; ".join(f"{a} -> {b}" for a, b in edges)
