"""Translate the causalforge registry to HiProF's observational grammar."""

from dataclasses import dataclass

import causalforge as cf

from ..docalculus import Query
from ..expression import ICD, Expression, Product, Sum, Term, render
from ..graph import ADMG


@dataclass(frozen=True)
class LibraryFormula:
    formula_id: str
    formula: str
    procedures: list[str]


def _kernel(expr: cf.Expr) -> Expression:
    if isinstance(expr, cf.Prob):
        return Term(expr.target, expr.given)
    if isinstance(expr, cf.Product):
        return Product(tuple(_kernel(f) for f in expr.factors))
    if isinstance(expr, cf.Sum):
        return Sum(expr.over, _kernel(expr.body))
    if isinstance(expr, cf.Ratio):
        # ID conditions a kernel by dividing it by its own marginal.
        body = _kernel(expr.numerator)
        given = body.outputs & expr.denominator.free_variables()
        marginal = cf.Sum(body.outputs - given, expr.numerator)
        if cf.simplify(marginal) != expr.denominator:
            raise ValueError(f"Not a conditional division: {cf.render(expr)}")
        return ICD(given, body)
    raise TypeError(f"Unknown causalforge expression: {expr!r}")


def library_formulas(graph: ADMG, query: Query) -> list[LibraryFormula]:
    """Run all five procedures on a fully observed, single-effect DAG."""
    if graph.bidirected:
        raise ValueError("causalforge requires a fully observed DAG")
    if (
        query.conditions
        or len(query.treatments) != 1
        or len(query.outcomes) != 1
    ):
        return []
    (treatment,) = query.treatments
    (outcome,) = query.outcomes
    dag = cf.DAG(graph.directed, nodes=graph.nodes)
    return [
        LibraryFormula(
            record.formula_id,
            render(_kernel(record.formula_ast), reserved=query.inputs),
            record.procedures,
        )
        for record in cf.identify(dag, treatment, outcome)
    ]
