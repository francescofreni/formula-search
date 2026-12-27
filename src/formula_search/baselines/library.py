"""Translate the id_formulas registry to HiProF's observational grammar."""

from dataclasses import dataclass

import id_formulas as lib
from hiprof.formula import parse_and_validate
from hiprof.formula.validation import ValidationError

from discovery.loop.library import using_library

from ..docalculus import Query
from ..expression import (
    ICD,
    Expression,
    Product,
    Sum,
    Term,
    condition,
    marginal,
    render,
)
from ..graph import ADMG


class UnsupportedFormula(ValueError):
    """A library formula could not be expressed in HiProF's kernel grammar."""


@dataclass(frozen=True)
class LibraryFormula:
    formula_id: str
    formula: str
    procedures: list[str]


def _kernel(expr: lib.Expr) -> Expression:
    if isinstance(expr, lib.Prob):
        return Term(expr.target, expr.given)
    if isinstance(expr, lib.Product):
        return Product(tuple(_kernel(f) for f in expr.factors))
    if isinstance(expr, lib.Sum):
        return Sum(expr.over, _kernel(expr.body))
    if isinstance(expr, lib.Ratio):
        body = _kernel(expr.numerator)
        den = expr.denominator
        if isinstance(expr.numerator, lib.Prob) and isinstance(den, lib.Prob):
            if (
                den.target <= body.outputs
                and body.inputs <= den.given <= body.inputs | body.outputs
            ):
                return ICD(den.target, body, den.given - body.inputs)
        given = body.outputs & den.free_variables()
        if lib.simplify(lib.Sum(body.outputs - given, expr.numerator)) != den:
            raise UnsupportedFormula(
                f"Not a conditional division: {lib.render(expr)}"
            )
        return ICD(given, body)
    raise TypeError(f"Unknown library expression: {expr!r}")


def _nested_fixing(
    record: lib.FormulaRecord, proof: lib.Derivation
) -> Expression:
    """Replay the original divisions before fraction simplification merges them."""
    details = proof.details
    kernels = []
    for steps in details["fixing_steps"]:
        body: Expression = Term(frozenset(record.query.graph.nodes))
        for step in steps:
            fixed = frozenset({step["fixed"]})
            if "markov_blanket" not in step:
                body = marginal(body, fixed)
                continue
            extra = body.outputs.intersection(step["markov_blanket"])
            if not extra:
                body = condition(body, fixed)
            elif extra == body.outputs - fixed:
                body = marginal(body, fixed)
            else:
                body = ICD(fixed, body, extra)
        kernels.append(body)

    summed = set(details["ancestral_set"]) - {record.query.outcome}
    result = marginal(Product(tuple(kernels)), summed)
    closed = frozenset(details["closed_variables"])
    if closed:
        return Sum(closed, Product((Term(closed), result)))
    return result


def _translate(record: lib.FormulaRecord, query: Query) -> str:
    def checked(kernel: Expression) -> str:
        formula = render(kernel, reserved=query.inputs)
        try:
            parse_and_validate(formula)
        except ValidationError as error:
            raise UnsupportedFormula(
                f"{record.formula_id}: {error}"
            ) from error
        return formula

    try:
        return checked(_kernel(record.formula_ast))
    except UnsupportedFormula:
        # Fixing can combine several conditional divisions into one fraction.
        for proof in record.derivations:
            if proof.procedure == "nested_fixing":
                return checked(_nested_fixing(record, proof))
        raise


def library_formulas(
    graph: ADMG, query: Query, library_dir: str | None = None
) -> list[LibraryFormula]:
    """Run the identification library for a single treatment and outcome."""
    if (
        query.conditions
        or len(query.treatments) != 1
        or len(query.outcomes) != 1
    ):
        return []
    (treatment,) = query.treatments
    (outcome,) = query.outcomes
    model = lib.ADMG(
        graph.nodes,
        graph.directed,
        [tuple(sorted(edge)) for edge in graph.bidirected],
    )
    with using_library(library_dir):
        registry = lib.identify(model, treatment, outcome)
    return [
        LibraryFormula(
            record.formula_id, _translate(record, query), record.procedures
        )
        for record in registry
    ]
