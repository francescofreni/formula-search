"""Certify an identifying formula with a Lean proof.

:func:`certify` translates the formula, searches for a derivation without a
model, and falls back to a language model only if that fails. In both cases
the certificate is the Lean file, and a formula is ``"verified"`` only if
Lean accepts it. No outcome other than ``"verified"`` says that a formula is
invalid: the searches are not complete.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Literal

from hiprof.formula import parse_and_validate
from hiprof.formula.formula import BaseKernel

from ..agentic.model import Model
from ..baselines.id import parse_query
from ..docalculus import Query
from ..expression import Expression
from ..graph import ADMG
from .checker import LeanProject, check
from .emit import Problem, lean_file
from .ir import (
    LeanExpr,
    UnsupportedFormula,
    base,
    from_expression,
    from_hiprof,
    variables,
)
from .llm import Attempt, prove_with_model
from .search import DEFAULT_BUDGET, Proof, SearchReport, Simplified, find_proof

Status = Literal["verified", "unchecked", "unproved", "unsupported"]
Method = Literal["deterministic", "model"]


@dataclass(frozen=True)
class Certificate:
    """The outcome of certifying one formula.

    :param status: ``"verified"`` if Lean accepts ``lean``; ``"unchecked"``
        if the deterministic search wrote a proof but no Lean project was
        given to check it; ``"unproved"`` if no proof was found or accepted;
        ``"unsupported"`` if the formula has no translation.
    :param method: How the proof in ``lean`` was written.
    :param lean: The Lean file, if a proof was written.
    :param detail: Why the status is not ``"verified"``.
    :param attempts: The proofs requested from the model.
    """

    status: Status
    method: Method | None = None
    lean: str | None = None
    detail: str = ""
    attempts: tuple[Attempt, ...] = ()
    route: Literal["direct", "rewrite"] | None = None
    proof: Proof | Simplified | None = field(default=None, repr=False)

    @property
    def verified(self) -> bool:
        return self.status == "verified"


def certify(
    graph: str | ADMG,
    query: str | Query,
    formula: str | Expression | LeanExpr,
    *,
    project: LeanProject | None = None,
    model: Model | None = None,
    attempts: int = 3,
    budget: int = DEFAULT_BUDGET,
    generalize: bool = False,
) -> Certificate:
    """Prove in Lean that ``formula`` equals ``query`` in ``graph``.

    :param graph: Acyclic directed mixed graph, or its hiprof syntax.
    :param query: The target, such as ``"p(Y | do(X))"``.
    :param formula: An observational formula in hiprof's syntax, or a kernel
        expression.
    :param project: Built PearlDoCalculus checkout; without it a proof found
        by the deterministic search is returned unchecked.
    :param model: Model for the fallback; without it there is none.
    :param attempts: The largest number of proofs to request from the model.
    :param budget: The largest number of goals and queries that the
        deterministic search may visit.
    :param generalize: Also emit a symbolic theorem over DAGs of this size.
    :raises ValueError: If the graph or the query is invalid.
    """
    admg = graph if isinstance(graph, ADMG) else ADMG.parse(graph)
    target = query if isinstance(query, Query) else _parse_query(admg, query)
    try:
        expr = _translate(formula)
    except (UnsupportedFormula, ValueError) as error:
        return Certificate("unsupported", detail=str(error))
    unknown = sorted({base(name) for name in variables(expr)} - admg.nodes)
    if unknown:
        return Certificate(
            "unsupported",
            detail=f"Not nodes of the graph: {', '.join(unknown)}.",
        )

    problem = Problem.of(admg, target, expr)
    detail = "The deterministic search found no derivation."
    report = SearchReport()
    proof = find_proof(admg, target, expr, budget=budget, report=report)
    if report.exhausted:
        detail = f"Deterministic proof search exhausted its budget ({budget})."
    if proof is not None:
        route: Literal["direct", "rewrite"] = (
            "rewrite" if isinstance(proof, Simplified) else "direct"
        )
        source = lean_file(problem, proof, generalize=generalize)
        if project is None:
            return Certificate(
                "unchecked",
                "deterministic",
                source,
                "No Lean project.",
                route=route,
                proof=proof,
            )
        verdict = check(source, project)
        if verdict.accepted:
            return Certificate(
                "verified", "deterministic", source, route=route, proof=proof
            )
        detail = (
            "Lean rejected the proof of the deterministic search:\n"
            + verdict.output
        )

    if model is None or project is None:
        return Certificate("unproved", detail=detail)
    if problem.versioned:
        return Certificate(
            "unproved",
            detail=f"{detail} The fallback does not cover a formula whose "
            "terms read two versions of a variable in one scope.",
        )
    made = prove_with_model(problem, model, project, attempts=attempts)
    if made and made[-1].check.accepted:
        return Certificate("verified", "model", made[-1].source, "", made)
    return Certificate(
        "unproved",
        detail=f"{detail} The model's {len(made)} proofs were rejected.",
        attempts=made,
    )


def _translate(formula: str | Expression | LeanExpr) -> LeanExpr:
    if isinstance(formula, str):
        return from_hiprof(formula)
    if isinstance(formula, LeanExpr):
        return formula
    return from_expression(formula)


def _parse_query(graph: ADMG, text: str) -> Query:
    kernel = parse_and_validate(text).formula
    if not isinstance(kernel, BaseKernel):
        raise ValueError("Expected a query such as p(Y | do(X)).")
    x, y, w = parse_query(
        graph,
        map(str, kernel.treatments),
        map(str, kernel.outputs),
        (str(v) for v in kernel.inputs if v not in kernel.treatments),
    )
    return Query(outcomes=y, treatments=x, conditions=w)
