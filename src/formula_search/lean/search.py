"""Deterministic search for a do-calculus derivation of a given formula.

:mod:`formula_search.derivation` searches forward, from a query to the
formulas that it can derive. Here the formula is known, so its own shape
gives the rules of probability, and only the rules of do-calculus are
searched. A goal pairs a query ``p(a | do(x), b)`` with the part of the
formula that must equal it:

- a base term must be a query without interventions that do-calculus proves
  equal to the goal (:func:`~formula_search.docalculus.equivalent_queries`);
- a sum is a marginalization, ``p(a | ...) = sum_{s} { p(a, s | ...) }``;
- a product is the chain rule, in some order of its factors;
- a quotient ``e / f`` is conditioning, ``p(a | c, ...) = p(a, c | ...) /
  p(c | ...)``;
- a sum with a weight, ``sum_{t} { p(t | c) e }``, is an average of an
  ``e`` that does not depend on ``t``, as in
  :func:`~formula_search.expression.average`.

If the formula as written has no such derivation, the search runs once more
on :func:`~formula_search.lean.ir.pulled` of it, in which every sum has
lost the factors that do not depend on its variables, and then on its
:func:`~formula_search.lean.ir.nestings`, in which a sum over several
variables is a sum over each in turn.

Last, the formula is rewritten into a simpler one that equals it
(:mod:`formula_search.lean.simplify`) and the search runs on the result.
This covers a formula with a part that equals no causal query, and a
formula whose terms read two versions of a variable in one scope, which is
searched only in this way.

Before each rule of probability the goal may move to any query in its
do-calculus class. The search tries the classes, the orders, and the
weights in a fixed order and returns the first proof found, so it is
deterministic, and it is exhaustive for derivations of this shape. A
``None`` result does not show that the formula is invalid.

The proofs are checked by Lean (:mod:`formula_search.lean.emit`), so a
mistake here can lose a proof but cannot certify a wrong formula.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import TypeAlias

from ..docalculus import Query, neighbours
from ..graph import ADMG
from .ir import (
    Div,
    LeanExpr,
    Mul,
    One,
    Prob,
    Sum,
    base,
    factors,
    has_versions,
    lowered,
    nestings,
    product,
    pulled,
    signature,
    variables,
)
from .simplify import Rewrite, refl, simplifications

Path: TypeAlias = tuple[Query, ...]

# Goals and queries of the do-calculus classes that one search may visit.
DEFAULT_BUDGET = 20_000


@dataclass(frozen=True)
class Base:
    """``query`` equals the base term ``expr`` by do-calculus along ``path``."""

    query: Query
    expr: Prob
    path: Path


@dataclass(frozen=True)
class Marginal:
    """Marginalization of ``expr.variables`` at the query ending ``path``."""

    query: Query
    expr: Sum
    path: Path
    premise: Proof


@dataclass(frozen=True)
class Chain:
    """The chain rule at the query ending ``path``.

    ``premises`` are in the order of the chain: each factor is conditioned
    on the outputs of the later ones.
    """

    query: Query
    expr: LeanExpr
    path: Path
    premises: tuple[Proof, ...]


@dataclass(frozen=True)
class Conditional:
    """Conditioning at the query ending ``path``, for a quotient."""

    query: Query
    expr: Div
    path: Path
    numerator: Proof
    denominator: Proof


@dataclass(frozen=True)
class Average:
    """An average over ``weight.outputs`` of a formula that ignores them.

    ``premise`` derives the rest of the summand, summed over the other
    variables of ``expr``, from the query ending ``path``, which does not
    mention the averaged variables.
    """

    query: Query
    expr: Sum
    path: Path
    weight: Prob
    premise: Proof


@dataclass(frozen=True)
class Pulled:
    """A derivation of :func:`~formula_search.lean.ir.pulled` of ``expr``.

    The two formulas are equal by the chain rule and by moving factors out
    of sums, without do-calculus.
    """

    query: Query
    expr: LeanExpr
    premise: Proof


@dataclass(frozen=True)
class Nested:
    """A derivation of ``variant``, one of the nestings of ``expr``.

    The two formulas are equal because a sum over several variables is a
    sum over each in turn (:func:`~formula_search.lean.ir.nestings`).
    """

    query: Query
    expr: LeanExpr
    variant: LeanExpr
    premise: Proof


Proof: TypeAlias = (
    Base | Marginal | Chain | Conditional | Average | Pulled | Nested
)


@dataclass(frozen=True)
class Simplified:
    """A derivation of a simpler formula that equals ``expr``.

    ``rewrite`` leads from ``expr`` to the simpler formula, without
    do-calculus except for Rule 1 inside a term, and ``premise`` derives
    that formula, :func:`~formula_search.lean.ir.lowered`, from the query.
    """

    query: Query
    expr: LeanExpr
    rewrite: Rewrite
    premise: Proof


class BudgetExceeded(RuntimeError):
    """The search visited more goals than its budget allows."""


@dataclass
class SearchReport:
    """Track exhaustion separately from failure of all available rules."""

    exhausted: bool = False


class Prover:
    """Derivations of formulas from queries in one graph.

    :param graph: The causal graph.
    :param budget: The largest number of goals and queries to visit.
    """

    def __init__(self, graph: ADMG, budget: int = DEFAULT_BUDGET) -> None:
        self.graph = graph
        self.budget = budget
        self.visited = 0
        self._neighbours: dict[Query, tuple[Query, ...]] = {}
        self._classes: dict[Query, tuple[tuple[Query, Path], ...]] = {}
        self._proofs: dict[tuple[Query, LeanExpr], Proof | None] = {}

    def prove(self, query: Query, expr: LeanExpr) -> Proof | None:
        """Return a derivation of ``query = expr``, or ``None``.

        :raises BudgetExceeded: If the search visits too many goals.
        """
        key = (query, expr)
        if key not in self._proofs:
            self._spend()
            kernel = signature(expr)
            matches = kernel is not None and kernel.outputs == query.outcomes
            self._proofs[key] = self._prove(query, expr) if matches else None
        return self._proofs[key]

    def _prove(self, query: Query, expr: LeanExpr) -> Proof | None:
        if isinstance(expr, Prob):
            target = Query(expr.outputs, frozenset(), expr.inputs)
            for member, path in self.equivalent(query):
                if member == target:
                    return Base(query, expr, path)
            return None
        if isinstance(expr, Sum):
            return self._marginal(query, expr) or self._average(query, expr)
        if isinstance(expr, Mul):
            return self._chain(query, expr)
        if isinstance(expr, Div):
            return self._conditional(query, expr)
        return None

    def _spend(self) -> None:
        self.visited += 1
        if self.visited > self.budget:
            raise BudgetExceeded(f"Visited more than {self.budget} goals.")

    def equivalent(self, query: Query) -> tuple[tuple[Query, Path], ...]:
        """Return the do-calculus class of ``query``, nearest first.

        Each member comes with a shortest path to it from ``query``, whose
        steps are single applications of Rule 2 or Rule 3 to one variable.
        """
        if query not in self._classes:
            paths: dict[Query, Path] = {query: (query,)}
            pending = deque([query])
            while pending:
                current = pending.popleft()
                self._spend()
                if current not in self._neighbours:
                    self._neighbours[current] = tuple(
                        neighbours(self.graph, current)
                    )
                for neighbour in self._neighbours[current]:
                    if neighbour not in paths:
                        paths[neighbour] = paths[current] + (neighbour,)
                        pending.append(neighbour)
            self._classes[query] = tuple(paths.items())
        return self._classes[query]

    def _marginal(self, query: Query, expr: Sum) -> Proof | None:
        for member, path in self.equivalent(query):
            if expr.variables & _mentioned(member):
                continue
            joint = Query(
                member.outcomes | expr.variables,
                member.treatments,
                member.conditions,
            )
            premise = self.prove(joint, expr.body)
            if premise is not None:
                return Marginal(query, expr, path, premise)
        return None

    def _average(self, query: Query, expr: Sum) -> Proof | None:
        parts = factors(expr.body)
        for index, weight in enumerate(parts):
            others = parts[:index] + parts[index + 1 :]
            if (
                not isinstance(weight, Prob)
                or not others
                or not weight.outputs
                or not weight.outputs <= expr.variables
                or weight.inputs & expr.variables
            ):
                continue
            rest = averaged(expr, weight)
            for member, path in self.equivalent(query):
                if weight.outputs & _mentioned(member):
                    continue
                premise = self.prove(member, rest)
                if premise is not None:
                    return Average(query, expr, path, weight, premise)
        return None

    def _chain(self, query: Query, expr: Mul) -> Proof | None:
        parts = factors(expr)
        kernels = [signature(part) for part in parts]
        if not parts or any(kernel is None for kernel in kernels):
            return None
        outputs = [kernel.outputs for kernel in kernels if kernel is not None]
        for member, path in self.equivalent(query):
            failed: set[frozenset[int]] = set()

            def place(
                remaining: frozenset[int],
                given: frozenset[str],
                member: Query = member,
                failed: set[frozenset[int]] = failed,
            ) -> tuple[Proof, ...] | None:
                """Order the remaining factors; the last is derived first."""
                if not remaining:
                    return ()
                if remaining in failed:
                    return None
                for index in sorted(remaining):
                    goal = Query(
                        outputs[index],
                        member.treatments,
                        member.conditions | given,
                    )
                    premise = self.prove(goal, parts[index])
                    if premise is None:
                        continue
                    earlier = place(
                        remaining - {index}, given | outputs[index]
                    )
                    if earlier is not None:
                        return earlier + (premise,)
                failed.add(remaining)
                return None

            premises = place(frozenset(range(len(parts))), frozenset())
            if premises is not None:
                return Chain(query, expr, path, premises)
        return None

    def _conditional(self, query: Query, expr: Div) -> Proof | None:
        bottom = signature(expr.denominator)
        if bottom is None:
            return None
        given = bottom.outputs
        for member, path in self.equivalent(query):
            if not given <= member.conditions:
                continue
            conditions = member.conditions - given
            joint = Query(
                member.outcomes | given, member.treatments, conditions
            )
            numerator = self.prove(joint, expr.numerator)
            if numerator is None:
                continue
            denominator = self.prove(
                Query(given, member.treatments, conditions), expr.denominator
            )
            if denominator is not None:
                return Conditional(query, expr, path, numerator, denominator)
        return None


def averaged(expr: Sum, weight: Prob) -> LeanExpr:
    """Return the summand of an average without its weight.

    The other factors of the body are multiplied in their order and summed
    over the variables of ``expr`` that the weight does not output.
    """
    others = [part for part in factors(expr.body) if part != weight]
    inner = expr.variables - weight.outputs
    rest = product(others)
    return Sum(inner, rest) if inner else rest


def find_proof(
    graph: ADMG,
    query: Query,
    expr: LeanExpr,
    *,
    budget: int = DEFAULT_BUDGET,
    report: SearchReport | None = None,
) -> Proof | Simplified | None:
    """Search for a derivation of ``query = expr`` in ``graph``.

    :param budget: The largest number of goals and queries to visit for the
        formula as written, and again for its simpler forms.
    :returns: The first derivation found, or ``None`` if there is none of
        the shapes searched or the budget runs out.
    """
    if not {base(name) for name in variables(expr)} <= graph.nodes:
        return None
    if not has_versions(expr):
        proof = _search(Prover(graph, budget), query, expr, report)
        if proof is not None:
            return proof
    return find_simplified(graph, query, expr, budget=budget, report=report)


def find_simplified(
    graph: ADMG,
    query: Query,
    expr: LeanExpr,
    *,
    budget: int = DEFAULT_BUDGET,
    report: SearchReport | None = None,
) -> Simplified | None:
    """Search for a derivation of a simpler formula that equals ``expr``.

    The simpler forms are those of
    :func:`~formula_search.lean.simplify.simplifications`, and for a formula
    with versions also the formula itself, which is then only lowered.
    """
    if not {base(name) for name in variables(expr)} <= graph.nodes:
        return None
    rewrites = simplifications(graph, expr)
    if has_versions(expr):
        rewrites.insert(0, refl(expr))
    prover = Prover(graph, budget)
    for rewrite in rewrites:
        simple = lowered(rewrite.after)
        if simple is None:
            continue
        premise = _search(prover, query, simple, report)
        if premise is not None:
            return Simplified(query, expr, rewrite, premise)
    return None


def _search(
    prover: Prover,
    query: Query,
    expr: LeanExpr,
    report: SearchReport | None = None,
) -> Proof | None:
    """Derive ``expr`` as written, pulled, or nested, within the budget."""
    if isinstance(expr, One) or signature(expr) is None:
        return None
    try:
        proof = _direct(prover, query, expr)
        if proof is not None:
            return proof
        for variant in nestings(expr):
            premise = _direct(prover, query, variant)
            if premise is not None:
                return Nested(query, expr, variant, premise)
    except BudgetExceeded:
        if report is not None:
            report.exhausted = True
    return None


def _direct(prover: Prover, query: Query, expr: LeanExpr) -> Proof | None:
    """Derive ``expr`` as written, or else with its sums pulled."""
    proof = prover.prove(query, expr)
    if proof is not None:
        return proof
    simpler = pulled(expr)
    if simpler == expr or signature(simpler) is None:
        return None
    premise = prover.prove(query, simpler)
    return None if premise is None else Pulled(query, expr, premise)


def _mentioned(query: Query) -> frozenset[str]:
    return query.outcomes | query.treatments | query.conditions
