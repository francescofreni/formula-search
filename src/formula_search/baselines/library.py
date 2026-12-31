"""Translate the id_formulas registry to HiProF's observational grammar."""

from dataclasses import dataclass

import id_formulas as lib
from hiprof.formula import parse_and_validate
from hiprof.formula.validation import ValidationError

from discovery.loop.library import using_library
from linear_id.admg import ADMG as LinearGraph
from linear_id.dictionary import PROCEDURES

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
        expected = lib.Sum(body.outputs - given, expr.numerator)
        if lib.simplify(expected) != lib.simplify(den):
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


def to_hiprof(expr: lib.Expr, query: Query) -> str:
    """Render a library or enumeration expression with scoped variable copies."""
    return render(_kernel(expr), reserved=query.inputs)


def _translate(record: lib.FormulaRecord, query: Query) -> str:
    def checked(formula: str) -> str:
        try:
            parse_and_validate(formula)
        except ValidationError as error:
            raise UnsupportedFormula(
                f"{record.formula_id}: {error}"
            ) from error
        return formula

    try:
        return checked(to_hiprof(record.formula_ast, query))
    except UnsupportedFormula:
        # Fixing can combine several conditional divisions into one fraction.
        for proof in record.derivations:
            if proof.procedure == "nested_fixing":
                kernel = _nested_fixing(record, proof)
                return checked(render(kernel, reserved=query.inputs))
        raise


def supports_query(query: Query) -> bool:
    return (
        not query.conditions
        and len(query.treatments) == len(query.outcomes) == 1
    )


def linear_graph(graph: ADMG) -> LinearGraph:
    """Use a stable variable order and canonical bidirected edge pairs."""
    return LinearGraph(
        tuple(sorted(graph.nodes)),
        graph.directed,
        frozenset((a, b) for a, b in map(sorted, graph.bidirected)),
    )


@dataclass(frozen=True)
class Library:
    """Native expressions shared by functional and distance comparisons."""

    records: list[lib.FormulaRecord]
    status: str

    def translated(self, query: Query) -> list[LibraryFormula]:
        return [
            LibraryFormula(r.formula_id, _translate(r, query), r.procedures)
            for r in self.records
        ]


def load_library(
    graph: ADMG,
    query: Query,
    library_dir: str | None = None,
    *,
    expanded: bool = False,
) -> Library:
    """Use only the original nine procedures unless explicitly expanded."""
    if not supports_query(query):
        return Library([], "unsupported_query")
    (treatment,) = query.treatments
    (outcome,) = query.outcomes
    model = linear_graph(graph).mixed()
    try:
        if expanded or library_dir is not None:
            with using_library(library_dir):
                registry = lib.identify(model, treatment, outcome)
        else:
            registry = lib.identify(
                model, treatment, outcome, procedures=PROCEDURES
            )
    except lib.EnumerationLimitError:
        return Library([], "enumeration_limit")
    return Library(list(registry), "ok" if registry else "no_formulas")


def library_formulas(
    graph: ADMG,
    query: Query,
    library_dir: str | None = None,
    *,
    expanded: bool = False,
) -> list[LibraryFormula]:
    """Return library formulas in HiProF syntax."""
    library = load_library(graph, query, library_dir, expanded=expanded)
    return library.translated(query)
