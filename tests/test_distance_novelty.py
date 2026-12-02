"""Novelty: distance to the nearest reference, on shared chains."""

import itertools
import random
from dataclasses import replace
from types import SimpleNamespace

import pytest

from distance_metric import (
    DistanceConfig,
    NoveltyConfig,
    estimate_distance,
    estimate_novelty,
)
from distance_metric import estimator as module
from distance_metric.configs import ADJUSTMENT_01_A_VS_B as PAIR
from distance_metric.configs import ADJUSTMENT_03_AUTOMATIC as AUTOMATIC
from formula_search.graph import ADMG

ADJUST_AB = "sum_{A, B} { p(A, B) p(Y | A, B, X) }"


def novelty_of_pair(pair: DistanceConfig, **changes) -> NoveltyConfig:
    """The first formula of ``pair`` against its second."""
    return replace(
        NoveltyConfig(
            graph=pair.graph,
            target=pair.target,
            formula=pair.formulas[0],
            references=pair.formulas[1:],
            optional_edges=pair.optional_edges,
            epsilon=pair.epsilon,
            delta=pair.delta,
            seed=pair.seed,
        ),
        **changes,
    )


def test_chain_count_is_a_union_bound_over_references():
    one = novelty_of_pair(PAIR)
    assert one.n_chains == PAIR.n_chains == 1060
    two = replace(one, references=(*one.references, ADJUST_AB))
    assert two.n_chains == 1199


@pytest.mark.parametrize(
    "changes",
    [
        {"references": ()},
        {"references": ("p(Y)", "")},
        {"references": "p(Y)"},
        {"formula": ""},
        {"epsilon": 0},
        {"delta": 1},
        {"optional_edges": "A -> X"},
    ],
)
def test_bad_config_values(changes):
    with pytest.raises(ValueError):
        replace(novelty_of_pair(PAIR), **changes)


def test_references_are_deduplicated_in_order():
    config = novelty_of_pair(
        PAIR, references=[PAIR.formulas[1], ADJUST_AB, PAIR.formulas[1]]
    )
    assert config.references == (PAIR.formulas[1], ADJUST_AB)
    assert config.pairwise().formulas == (PAIR.formulas[0], *config.references)


@pytest.mark.parametrize("pair", [PAIR, replace(AUTOMATIC, epsilon=0.2)])
def test_one_reference_reproduces_the_pairwise_distance(pair):
    pairwise = estimate_distance(pair)
    novelty = estimate_novelty(novelty_of_pair(pair))
    assert novelty.novelty == novelty.distances[0] == pairwise.distance
    assert novelty.nearest == pair.formulas[1]
    assert novelty.n_chains == pairwise.n_chains
    assert novelty.verifier_calls == pairwise.verifier_calls
    assert novelty.verifier_call_budget == pairwise.verifier_call_budget
    assert novelty.interval == pairwise.interval
    assert novelty.sampling_mode == pairwise.sampling_mode
    assert (
        novelty.topological_order_counts == pairwise.topological_order_counts
    )


def test_a_formula_among_its_references_has_zero_novelty():
    result = estimate_novelty(
        novelty_of_pair(
            PAIR, references=(PAIR.formulas[1], PAIR.formulas[0]), epsilon=0.4
        )
    )
    assert result.distances == (0.5, 0.0)
    assert (result.novelty, result.nearest) == (0.0, PAIR.formulas[0])


# Formulas named by the edges that break them; validity only falls as
# edges are added, as for real formulas.
EDGES = ("A -> X", "B -> Y", "A <-> Y")
BREAKS = {
    "c": [{"A -> X"}],
    "r1": [{"A -> X", "B -> Y"}],  # needs both edges to fail
    "r2": [{"A <-> Y"}],
}


def truth(graph: str, formula: str) -> bool:
    edges = set(graph.split("; "))
    return not any(needed <= edges for needed in BREAKS[formula])


def exact(reference: str) -> float:
    total = 0.0
    orders = list(itertools.permutations(EDGES))
    for order in orders:
        graphs = ["; ".join((PAIR.graph, *order[:k])) for k in range(4)]
        own = {i for i, g in enumerate(graphs) if truth(g, "c")}
        other = {i for i, g in enumerate(graphs) if truth(g, reference)}
        total += len(own ^ other) / len(own | other)
    return total / len(orders)


def test_distances_match_enumeration_on_shared_chains(monkeypatch):
    calls = []

    def factory(graph):
        def check(target, formula, target_bound):
            calls.append((graph, formula))
            random.getrandbits(64)  # Simulate the verifier's randomness.
            return truth(graph, formula)

        return SimpleNamespace(check=check)

    monkeypatch.setattr(module, "HPFalsifier", factory)
    config = replace(
        novelty_of_pair(PAIR, optional_edges=EDGES),
        formula="c",
        references=("r1", "r2"),
    )
    state = random.getstate()
    result = estimate_novelty(config)
    assert random.getstate() == state
    assert result.references == ("r1", "r2")
    for reference, distance in zip(
        result.references, result.distances, strict=True
    ):
        assert distance == pytest.approx(exact(reference), abs=0.05)
    assert result.novelty == min(result.distances)
    assert result.nearest == "r1"
    assert result.verifier_calls == len(calls)
    assert result.verifier_calls <= result.verifier_call_budget

    # Separate pairwise estimates search the formula's boundary once per
    # reference, so sharing the chains costs fewer verifier calls.
    separate = sum(
        estimate_distance(
            replace(PAIR, optional_edges=EDGES, formulas=("c", reference))
        ).verifier_calls
        for reference in config.references
    )
    assert result.verifier_calls < separate

    calls.clear()
    again = estimate_novelty(config)
    assert again.distances == result.distances
    assert again.verifier_calls == len(calls)


def test_every_formula_must_hold_on_the_base_graph():
    with pytest.raises(ValueError, match=r"^formula failed"):
        estimate_novelty(novelty_of_pair(PAIR, formula="p(Y | X)"))
    with pytest.raises(ValueError, match=r"references\[1\] 'p\(Y \| X\)'"):
        estimate_novelty(
            novelty_of_pair(PAIR, references=(PAIR.formulas[1], "p(Y | X)"))
        )


def test_dags_stay_dags_without_bidirected_additions(monkeypatch):
    nodes = ADMG.parse(AUTOMATIC.graph).nodes
    real = module.HPFalsifier

    def only_dags(graph):
        assert ADMG.parse_dag(graph).nodes == nodes
        return real(graph)

    monkeypatch.setattr(module, "HPFalsifier", only_dags)
    result = estimate_novelty(
        novelty_of_pair(
            AUTOMATIC,
            references=(AUTOMATIC.formulas[1], ADJUST_AB),
            include_bidirected=False,
            epsilon=0.25,
        )
    )
    assert 0 <= result.novelty <= 1
    assert result.sampling_mode == "uniform_topological_orders"
