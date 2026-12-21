"""Tests of the closed form, the factored oracle and the span solver."""

from __future__ import annotations

import random

import pytest
from flint import fmpq, fmpq_mat
from id_formulas.expressions import Expr, Prob, Product, Sum
from id_formulas.graph import DAG
from id_formulas.numeric import CausalBayesNet
from id_formulas.numeric import evaluate as float_evaluate

from discovery.dag import Dag
from linear_id import (
    DiscreteModel,
    characterize,
    is_valid,
    library_gap,
    representatives,
    solve_by_evaluation,
    span_solve,
)
from linear_id.characterization import minors
from linear_id.dictionary import (
    factorization_terms,
    library_terms,
    unique,
)
from linear_id.factored import model_batch, model_batch_at, small_primes

BACKDOOR = Dag.build(["T", "Y", "Z"], [("Z", "T"), ("Z", "Y"), ("T", "Y")])
CHAIN = Dag.build(["M", "T", "Y"], [("T", "M"), ("M", "Y")])
FRONTDOOR = Dag.build(
    ["M", "T", "Y", "Z"],
    [("Z", "T"), ("Z", "Y"), ("T", "M"), ("M", "Y")],
)
MEDIATOR = Sum(
    frozenset({"M"}),
    Product((Prob({"M"}, {"T"}), Prob({"Y"}, {"M"}))),
)
GRAPHS = [BACKDOOR, CHAIN, FRONTDOOR]


def _float_value(
    dag: Dag, net: CausalBayesNet, expr: Expr, y: int, t: int
) -> float:
    return float_evaluate(expr, net.joint(), {"T": t, "Y": y})


def _random_net(dag: Dag, seed: int) -> CausalBayesNet:
    return CausalBayesNet.random(DAG(dag.edges, dag.nodes), 2, seed=seed)


# -- Closed form -----------------------------------------------------------


def test_frontdoor_closed_form() -> None:
    closed = characterize(FRONTDOOR, "T", "Y", 1, 1)
    statements = {str(s) for s in closed.local_markov}
    assert statements == {"M _||_ {Z} | T", "Y _||_ {T} | M, Z"}
    assert closed.generators == 6
    assert closed.saturating == (("Z",), ("T", "Z"), ("M", "T", "Z"))
    assert "F_g" in closed.describe()


def test_complete_graph_has_no_constraints() -> None:
    closed = characterize(BACKDOOR, "T", "Y", 1, 1)
    assert closed.local_markov == ()
    assert closed.generators == 0


@pytest.mark.parametrize(("dag", "expected"), [(CHAIN, 2), (FRONTDOOR, 6)])
def test_local_minors_span_measured_quadrics(dag: Dag, expected: int) -> None:
    """The local Markov minors span the degree-2 vanishing ideal."""
    model = DiscreteModel(dag)
    closed = characterize(dag, "T", "Y", 1, 1)
    space = solve_by_evaluation(model, "T", "Y", 1, 1, 2)
    basis = space.basis.representatives
    position = {monomial: j for j, monomial in enumerate(basis)}
    quadrics = [
        [form.get(monomial, 0) for monomial in basis]
        for statement in closed.local_markov
        for form in minors(model, statement)
    ]
    measured = [list(v) for v in space.vanishing_basis]
    assert len(measured) == expected
    assert len(position) == len(basis)
    rank = fmpq_mat(quadrics).rank()
    joint = fmpq_mat(quadrics + measured).rank()
    assert rank == joint == expected


# -- Oracle ----------------------------------------------------------------


@pytest.mark.parametrize("dag", GRAPHS)
def test_library_formulas_are_valid(dag: Dag) -> None:
    for formula in library_terms(dag, "T", "Y"):
        verdict = is_valid(dag, "T", "Y", 1, 1, formula)
        assert verdict.valid and verdict.admissible
        assert verdict.error <= 2.0**-64


def test_unadjusted_conditional_rejected_with_exact_witness() -> None:
    model = DiscreteModel(BACKDOOR)
    formula = Prob({"Y"}, {"T"})
    verdict = is_valid(BACKDOOR, "T", "Y", 1, 1, formula)
    assert not verdict.valid and verdict.error == 0.0
    assert verdict.witness is not None
    point = model_batch_at(model, "T", "Y", 1, 1, [verdict.witness], None)
    value, ok = point.points.evaluate(formula, {"T": 1, "Y": 1})
    assert ok[0] and value[0] != point.theta[0]


def test_mediator_formula_depends_on_graph() -> None:
    assert is_valid(CHAIN, "T", "Y", 1, 1, MEDIATOR).valid
    assert not is_valid(FRONTDOOR, "T", "Y", 1, 1, MEDIATOR).valid


@pytest.mark.parametrize("dag", GRAPHS)
def test_oracle_agrees_with_float_evaluation(dag: Dag) -> None:
    """Independent check: the library's float evaluator on random CPTs."""
    terms, _ = factorization_terms(dag.nodes, "T", "Y", 2, 3)
    nets = [_random_net(dag, seed) for seed in range(3)]
    for term in terms:
        expected = [n.interventional("T", 1, "Y")[1] for n in nets]
        values = [_float_value(dag, n, term, 1, 1) for n in nets]
        close = all(
            abs(a - b) < 1e-9 for a, b in zip(values, expected, strict=True)
        )
        assert is_valid(dag, "T", "Y", 1, 1, term).valid == close


def test_factored_evaluation_is_consistent_mod_p() -> None:
    model = DiscreteModel(FRONTDOOR)
    prime = small_primes(1)[0]
    batch = model_batch(model, "T", "Y", 0, 1, 5, random.Random(3), prime)
    for formula in library_terms(FRONTDOOR, "T", "Y"):
        values, ok = batch.points.evaluate(formula, {"T": 1, "Y": 0})
        assert ok.all()
        assert (values == batch.theta).all()


# -- Span solver -----------------------------------------------------------


def _combination(coefficients: tuple[fmpq, ...], values: list[float]) -> float:
    return sum(
        float(c) * v for c, v in zip(coefficients, values, strict=True) if c
    )


@pytest.mark.parametrize("dag", GRAPHS)
def test_span_solution_checked_by_float_evaluation(dag: Dag) -> None:
    model = DiscreteModel(dag)
    found, _ = factorization_terms(dag.nodes, "T", "Y", 2, 3)
    terms = unique(library_terms(dag, "T", "Y") + found)
    solution = span_solve(model, "T", "Y", 1, 1, terms)
    assert solution.particular is not None
    for seed in range(3):
        net = _random_net(dag, seed)
        values = [_float_value(dag, net, term, 1, 1) for term in terms]
        target = net.interventional("T", 1, "Y")[1]
        assert _combination(solution.particular, values) == pytest.approx(
            target, abs=1e-9
        )
        for relation in solution.relations + solution.identities:
            assert _combination(relation, values) == pytest.approx(
                0.0, abs=1e-9
            )


def test_backdoor_recovered_among_invalid_terms() -> None:
    model = DiscreteModel(BACKDOOR)
    terms, _ = factorization_terms(BACKDOOR.nodes, "T", "Y", 1, 2)
    solution = span_solve(model, "T", "Y", 1, 1, terms)
    assert solution.particular is not None
    support = [terms[j] for j, c in enumerate(solution.particular) if c]
    assert len(support) == 1
    assert is_valid(BACKDOOR, "T", "Y", 1, 1, support[0]).valid
    assert any(not is_valid(BACKDOOR, "T", "Y", 1, 1, x).valid for x in terms)


def test_chain_relation_combines_invalid_terms() -> None:
    """P(y|m) = P(y|m,t) on the chain is a relation of invalid terms."""
    model = DiscreteModel(CHAIN)
    terms = [
        Prob({"Y"}, {"T"}),
        Sum(frozenset({"M"}), Product((Prob({"M"}), Prob({"Y"}, {"M"})))),
        Sum(
            frozenset({"M"}),
            Product((Prob({"M"}), Prob({"Y"}, {"M", "T"}))),
        ),
    ]
    solution = span_solve(model, "T", "Y", 1, 1, terms)
    assert solution.particular == (fmpq(1), fmpq(0), fmpq(0))
    assert solution.relations == ((fmpq(0), fmpq(1), fmpq(-1)),)
    assert solution.identities == ()
    for term in terms[1:]:
        assert not is_valid(CHAIN, "T", "Y", 1, 1, term).valid


def test_representatives_api() -> None:
    solution = representatives(FRONTDOOR, "T", "Y", 1, 1, s_max=2)
    assert solution.particular is not None
    assert solution.relations
    assert solution.error <= 2.0**-64


# -- Library gap -----------------------------------------------------------


def test_chain_gap_is_the_hand_built_relation() -> None:
    model = DiscreteModel(CHAIN)
    terms = [
        Prob({"Y"}, {"T"}),
        Sum(frozenset({"M"}), Product((Prob({"M"}), Prob({"Y"}, {"M"})))),
        Sum(
            frozenset({"M"}),
            Product((Prob({"M"}), Prob({"Y"}, {"M", "T"}))),
        ),
    ]
    gap = library_gap(span_solve(model, "T", "Y", 1, 1, terms), [0])
    assert gap.contained and gap.w_gap == 0
    assert (gap.relations, gap.library_relations, gap.gap) == (1, 0, 1)
    assert gap.gap_basis == ((fmpq(0), fmpq(1), fmpq(-1)),)


@pytest.mark.parametrize("dag", GRAPHS)
def test_library_contained_and_gap_relations_vanish_on_model(dag: Dag) -> None:
    model = DiscreteModel(dag)
    library = library_terms(dag, "T", "Y")
    found, _ = factorization_terms(dag.nodes, "T", "Y", 2, 3)
    terms = unique(library + found)
    gap = library_gap(
        span_solve(model, "T", "Y", 1, 1, terms), range(len(library))
    )
    assert gap.contained and gap.w_gap == 0
    assert gap.relations == gap.library_relations + gap.gap
    assert gap.library_distinct <= gap.library
    for seed in range(3):
        net = _random_net(dag, seed)
        values = [_float_value(dag, net, term, 1, 1) for term in terms]
        for row in gap.gap_basis:
            assert _combination(row, values) == pytest.approx(0.0, abs=1e-9)


def test_invalid_library_is_not_contained() -> None:
    model = DiscreteModel(BACKDOOR)
    terms = unique([Prob({"Y"}, {"T"})] + library_terms(BACKDOOR, "T", "Y"))
    solution = span_solve(model, "T", "Y", 1, 1, terms)
    assert not library_gap(solution, [0]).contained
    assert library_gap(solution, range(1, len(terms))).contained
