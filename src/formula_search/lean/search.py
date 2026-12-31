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

One candidate stream starts with the original expression (zero rewrites)
and continues with proof-producing algebraic transformations. Each candidate
uses the same causal solver, including pulling constant factors out of sums
and trying nested orders. Versioned terms must lower to the underlying
expression language before that solver can use them.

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
from collections.abc import Iterator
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
from .simplify import Rewrite, eliminate, refl, simplifications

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


def _candidates(
    graph: ADMG, expr: LeanExpr, rewrites_only: bool
) -> Iterator[Rewrite]:
    """Delay all algebraic work until the identity candidate fails."""
    if not rewrites_only or has_versions(expr):
        yield refl(expr)
    forms = simplifications(graph, expr)
    yield from forms
    seen = {expr, *(step.after for step in forms)}
    for step in [*forms, refl(expr)]:
        reduction = eliminate(graph, step.after)
        if reduction.after not in seen:
            seen.add(reduction.after)
            yield Rewrite(expr, reduction.after, "trans", (step, reduction))


def find_proof(
    graph: ADMG,
    query: Query,
    expr: LeanExpr,
    *,
    budget: int = DEFAULT_BUDGET,
    report: SearchReport | None = None,
    rewrites_only: bool = False,
) -> Proof | Simplified | None:
    """Search for a derivation of ``query = expr`` in ``graph``.

    :param budget: The largest number of goals and queries to visit for the
        formula as written, and again for its simpler forms.
    :param rewrites_only: Skip the original unversioned term for ablations.
    :returns: The first derivation found, or ``None`` if there is none of
        the shapes searched or the budget runs out.
    """
    if not {base(name) for name in variables(expr)} <= graph.nodes:
        return None
    rewritten = Prover(graph, budget)
    for step in _candidates(graph, expr, rewrites_only):
        identity = step.trivial and not has_versions(expr)
        candidate = expr if identity else lowered(step.after)
        if candidate is None:
            continue
        # Preserve the full allowance for rewrites even after an expensive
        # unsuccessful attempt on the original expression.
        prover = Prover(graph, budget) if identity else rewritten
        proof = _search(prover, query, candidate, report)
        if proof is not None:
            if identity:
                return proof
            return Simplified(query, expr, step, proof)
    return None


def find_simplified(
    graph: ADMG,
    query: Query,
    expr: LeanExpr,
    *,
    budget: int = DEFAULT_BUDGET,
    report: SearchReport | None = None,
) -> Simplified | None:
    """Return the unified search result with an explicit rewrite witness."""
    proof = find_proof(graph, query, expr, budget=budget, report=report)
    if proof is None or isinstance(proof, Simplified):
        return proof
    return Simplified(query, expr, refl(expr), proof)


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
