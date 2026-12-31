"""Tests of the linear system representation on ADMGs (latent variables)."""

from __future__ import annotations

import random
from typing import Any

import pytest
from flint import fmpq
from id_formulas.admg import ADMG
from id_formulas.api import identify
from id_formulas.expressions import Expr, Prob
from id_formulas.graph import DAG
from id_formulas.numeric import CausalBayesNet, Distribution
from id_formulas.numeric import evaluate as float_evaluate

from discovery.dag import Dag
from linear_id import (
    EvaluationSpace,
    IdentificationSpace,
    bidirected_cliques,
    clique_dag,
    identification_formulas,
    is_valid,
    latent_model,
)
from linear_id.model import DiscreteModel, evaluate

BOW = ADMG(["T", "Y"], [("T", "Y")], [("T", "Y")])
FRONTDOOR = ADMG(["M", "T", "Y"], [("T", "M"), ("M", "Y")], [("T", "Y")])
# The front-door ADMG with an extra cause Z -> T; still identified.
CONFOUNDED = ADMG(
    ["M", "T", "Y", "Z"],
    [("Z", "T"), ("T", "M"), ("M", "Y")],
    [("T", "Y")],
)


def _model(space: IdentificationSpace | EvaluationSpace) -> DiscreteModel:
    if isinstance(space, IdentificationSpace):
        return space.system.model
    return space.model


def _frontdoor() -> Expr:
    registry = identify(
        FRONTDOOR, "T", "Y", procedures=["frontdoor_adjustment"]
    )
    formulas = [record.formula_ast for record in registry]
    assert len(formulas) == 1
    return formulas[0]


def test_cliques() -> None:
    triangle = ADMG(["A", "B", "C"], [], [("A", "B"), ("B", "C"), ("A", "C")])
    assert bidirected_cliques(triangle) == (("A", "B", "C"),)
    realization = clique_dag(triangle)
    assert realization.latents == ("U0",)
    assert set(realization.dag.edges) == {
        ("U0", "A"),
        ("U0", "B"),
        ("U0", "C"),
    }
    path = ADMG(["A", "B", "C"], [], [("A", "B"), ("B", "C")])
    assert bidirected_cliques(path) == (("A", "B"), ("B", "C"))
    assert len(clique_dag(path).latents) == 2
    assert clique_dag(ADMG(["A", "B"], [("A", "B")])).latents == ()


def test_latent_names_avoid_observed_names() -> None:
    graph = ADMG(["U0", "Y"], [], [("U0", "Y")])
    assert clique_dag(graph).latents == ("U1",)


def test_latent_model_sums_latents_out() -> None:
    model = latent_model(FRONTDOOR, latent_states=3)
    assert model.nodes == ("M", "T", "Y")
    assert model.latent == ("U0",)
    assert model.size == 8
    assert len(model.full_states) == 24
    eta = model.random_parameters(random.Random(0))
    p = [evaluate(poly, eta) for poly in model.joint]
    assert sum(p, fmpq(0)) == 1
    with pytest.raises(ValueError, match="latent"):
        model.check_query("U0", "Y", 1, 1)


@pytest.mark.parametrize(
    ("dag", "k"),
    [
        (Dag.build(["T", "Y"], [("T", "Y")]), 2),
        (Dag.build(["M", "T", "Y"], [("T", "M"), ("M", "Y")]), 2),
        (Dag.build(["T", "Y", "Z"], [("Z", "T"), ("Z", "Y"), ("T", "Y")]), 3),
    ],
)
@pytest.mark.parametrize("method", ["coefficients", "evaluation"])
def test_admg_without_bidirected_edges_matches_dag(
    dag: Dag, k: int, method: str
) -> None:
    graph = ADMG(dag.nodes, dag.edges)
    a = identification_formulas(dag, "T", "Y", k, 1, 1, method=method)
    b = identification_formulas(graph, "T", "Y", k, 1, 1, method=method)
    assert a.kernel_basis == b.kernel_basis
    assert a.vanishing_basis == b.vanishing_basis
    assert [f.render() for f in a.formulas] == [f.render() for f in b.formulas]


@pytest.mark.parametrize("k", [1, 2])
@pytest.mark.parametrize("method", ["coefficients", "evaluation"])
def test_bow_has_no_formula(k: int, method: str) -> None:
    space = identification_formulas(BOW, "T", "Y", k, 1, 1, method=method)
    assert space.formulas == ()
    assert _model(space).cards["U0"] == k + 1
    assert len(identify(BOW, "T", "Y")) == 0


@pytest.mark.parametrize("symmetry", [False, True])
def test_frontdoor_is_the_only_formula_of_degree_four(symmetry: bool) -> None:
    space = identification_formulas(
        FRONTDOOR, "T", "Y", 4, 1, 1, method="evaluation", symmetry=symmetry
    )
    assert isinstance(space, EvaluationSpace)
    assert space.model.cards["U0"] == 5
    assert len(space.formulas) == 1
    assert space.vanishing_basis == ()
    # Equal to the front-door formula as a function on the whole simplex.
    model = space.model
    rng = random.Random(3)
    for _ in range(3):
        weights = [rng.randint(1, 50) for _ in model.states]
        total = sum(weights)
        p = [fmpq(w, total) for w in weights]
        value = space.formulas[0].evaluate(p[:-1])
        assert value is not None
        dist = Distribution(
            model.nodes,
            {v: range(2) for v in model.nodes},
            {s: w / total for s, w in zip(model.states, weights, strict=True)},
        )
        expected = float_evaluate(_frontdoor(), dist, {"T": 1, "Y": 1})
        assert float(value) == pytest.approx(expected, abs=1e-12)


def test_no_formula_below_the_frontdoor_degree() -> None:
    for k in (1, 2, 3):
        space = identification_formulas(
            FRONTDOOR, "T", "Y", k, 1, 1, method="evaluation"
        )
        assert space.formulas == ()


def test_formulas_match_numeric_latent_model() -> None:
    space = identification_formulas(
        CONFOUNDED, "T", "Y", 4, 1, 1, method="evaluation", symmetry=True
    )
    assert isinstance(space, EvaluationSpace)
    assert space.formulas
    model = space.model
    eta = model.random_parameters(random.Random(5))
    tables = model.cpt_values(eta)
    net = CausalBayesNet(
        DAG(model.dag.edges, model.dag.nodes),
        {node: range(model.cards[node]) for node in model.variables},
        {
            node: {
                given: [float(value) for value in row]
                for given, row in table.items()
            }
            for node, table in tables.items()
        },
    )
    expected = net.interventional("T", 1, "Y")[1]
    joint = net.joint(observed=model.nodes)
    p = [
        fmpq(*float(joint.table[state]).as_integer_ratio())
        for state in model.states[:-1]
    ]
    exact_p = [evaluate(poly, eta) for poly in model.joint]
    theta = evaluate(model.target("T", "Y", 1, 1), eta)
    for formula in space.formulas:
        value = formula.evaluate(p)
        assert value is not None
        assert float(value) == pytest.approx(expected, abs=1e-12)
        assert formula.evaluate(exact_p[:-1]) == theta


def test_is_valid_on_admg() -> None:
    verdict = is_valid(FRONTDOOR, "T", "Y", 1, 1, _frontdoor())
    assert verdict.valid
    naive = Prob(frozenset({"Y"}), frozenset({"T"}))
    verdict = is_valid(FRONTDOOR, "T", "Y", 1, 1, naive)
    assert not verdict.valid
    assert verdict.witness is not None


def test_latent_states_options() -> None:
    with pytest.raises(ValueError, match="allow_small_latents"):
        identification_formulas(BOW, "T", "Y", 3, 1, 1, latent_states=2)
    space = identification_formulas(
        BOW, "T", "Y", 3, 1, 1, latent_states=2, allow_small_latents=True
    )
    assert _model(space).cards["U0"] == 2
    with pytest.raises(ValueError, match="ADMG"):
        identification_formulas(
            Dag.build(["T", "Y"], [("T", "Y")]),
            "T",
            "Y",
            1,
            1,
            1,
            latent_states=2,
        )


def _random_admg(rng: random.Random, n: int) -> ADMG:
    """A random ADMG over T, Y and n - 2 more nodes, with T before Y."""
    nodes = ["T", *(f"V{i}" for i in range(n - 2)), "Y"]
    order = nodes[:]
    rng.shuffle(order)
    if order.index("Y") < order.index("T"):
        i, j = order.index("T"), order.index("Y")
        order[i], order[j] = order[j], order[i]
    directed = [
        (a, b)
        for i, a in enumerate(order)
        for b in order[i + 1 :]
        if rng.random() < 0.4
    ]
    bidirected = [
        (a, b)
        for i, a in enumerate(nodes)
        for b in nodes[i + 1 :]
        if rng.random() < 0.5
    ]
    return ADMG(nodes, directed, bidirected)


def _full_product(
    model: DiscreteModel, rows: list[tuple[int, ...]], modulus: int | None
) -> tuple[Any, Any]:
    """The joint and theta from the joint over all variables (the
    evaluation before latent elimination)."""
    import numpy as np

    from linear_id.factored import Arithmetic, _cpt_tables, _product

    arithmetic = Arithmetic(modulus)
    if modulus is None:
        free = np.empty((len(rows), len(rows[0])), dtype=object)
        for i, row in enumerate(rows):
            for j, value in enumerate(row):
                free[i, j] = fmpq(value)
    else:
        free = np.array(rows, dtype=np.int64) % modulus
    tables = _cpt_tables(model, free, arithmetic)
    hidden = tuple(1 + model.position[v] for v in model.latent)
    joint = arithmetic.total(_product(model, tables, arithmetic), hidden)
    mutilated = _product(model, tables, arithmetic, skip="T")
    index: list[object] = [slice(None)]
    for v in model.variables:
        index.append({"T": 1, "Y": 1}.get(v, slice(None)))
    sliced = mutilated[tuple(index)]
    theta = arithmetic.total(sliced, tuple(range(1, sliced.ndim)))
    return joint, theta


@pytest.mark.parametrize("states", [2, 3])
def test_latent_elimination_matches_full_joint(states: int) -> None:
    import numpy as np

    from linear_id.factored import model_batch_at, small_primes

    rng = random.Random(states)
    overlapping = 0
    for _ in range(8):
        graph = _random_admg(rng, rng.choice([3, 4, 5]))
        model = latent_model(graph, latent_states=states)
        cliques = bidirected_cliques(graph)
        overlapping += any(
            set(a) & set(b) for a in cliques for b in cliques if a != b
        )
        width = len(model.parameters)
        rows = [
            tuple(rng.randint(1, 50) for _ in range(width)) for _ in range(2)
        ]
        # Exact: against the polynomials p_G and theta_G.
        batch = model_batch_at(model, "T", "Y", 1, 1, rows, None)
        joint = batch.points.joint.reshape(len(rows), -1)
        for i, row in enumerate(rows):
            eta = [fmpq(v) for v in row]
            expected = [evaluate(poly, eta) for poly in model.joint]
            assert list(joint[i]) == expected
            assert batch.theta[i] == evaluate(
                model.target("T", "Y", 1, 1), eta
            )
        # Modular: against the joint over all variables.
        prime = small_primes(1)[0]
        batch = model_batch_at(model, "T", "Y", 1, 1, rows, prime)
        full, theta = _full_product(model, rows, prime)
        assert np.array_equal(batch.points.joint, full)
        assert np.array_equal(batch.theta, theta)
    assert overlapping


def test_large_latent_model_builds_lazily() -> None:
    from linear_id.factored import elimination_order, model_batch

    graph = ADMG(
        ["T", "V0", "V1", "V2", "V3", "Y"],
        [("T", "V0"), ("V0", "Y"), ("V1", "Y"), ("V2", "T")],
        [("T", "V1"), ("V1", "V2"), ("V2", "V3"), ("V3", "Y"), ("V0", "V3")],
    )
    model = latent_model(graph, latent_states=13)
    assert "full_states" not in vars(model)
    order, cells = elimination_order(model)
    assert len(order) == 5
    assert cells < 2**6 * 13**3
    batch = model_batch(model, "T", "Y", 1, 1, 2, random.Random(0), 2**31 - 1)
    assert batch.points.joint.shape == (2, *([2] * 6))
    assert "full_states" not in vars(model)
