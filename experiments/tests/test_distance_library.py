import random
from dataclasses import replace
from itertools import combinations

import pytest
from hiprof import HPFalsifier
from id_formulas.expressions import Prob, Product

from distance_metric import configs, estimate_distance
from distance_metric.estimator import _pair_distances, _pair_means
from experiments.distance_metric_library.analysis import (
    to_matrix,
    triangle_violations,
)
from experiments.distance_metric_library.convert import formula_string
from experiments.distance_metric_library.exact import exact_distances
from experiments.distance_metric_library.oracle import (
    _latent_dag,
    discrete_table,
    hiprof_table,
)
from experiments.distance_metric_library.reference import TIER_A, TIER_B

REFERENCES = (TIER_A, TIER_B)


@pytest.mark.parametrize("reference", REFERENCES, ids=lambda r: r.name)
def test_library_formulas_translate_to_distinct_valid_hiprof_formulas(
    reference,
):
    formulas = reference.formulas
    assert len(set(formulas)) == len(formulas) == len(reference.registry)
    falsifier = HPFalsifier(reference.graph)
    for formula in formulas:
        assert falsifier.check(reference.target, formula, target_bound=1e-14)
    # The independent discrete check agrees on the base graph.
    table = discrete_table(
        reference.graph,
        reference.treatment,
        reference.outcome,
        reference.expressions,
        edges=(),
        models=2,
    )
    assert all(table[0])


def test_tier_sizes_match_the_plan():
    assert len(TIER_A.formulas) == 4
    assert len(TIER_B.formulas) == 19


def test_products_are_written_in_sequential_order():
    expr = Product((Prob({"Y"}, {"A", "T"}), Prob({"A"})))
    assert formula_string(expr, "T") == "p(A) p(Y | A, T)"


def test_frontdoor_rebinding_uses_a_primed_copy():
    frontdoor = TIER_A.formulas[TIER_A.labels.index("FD{M}")]
    assert "sum_{T'}" in frontdoor and "p(T')" in frontdoor


def test_bidirected_edges_become_latent_parents():
    dag = _latent_dag("A -> B; A <-> B; B <-> C")
    assert dag.parents("A") == {"U0"}
    assert dag.parents("B") == {"A", "U0", "U1"}
    assert dag.parents("C") == {"U1"}


def test_pair_output_agrees_with_mean_of_pairs():
    config = replace(configs.ADJUSTMENT_04_THREE_FORMULAS, epsilon=0.25)
    result = estimate_distance(config, record_chains=True)
    assert len(result.pair_distances) == 3
    assert result.distance == pytest.approx(
        sum(result.pair_distances.values()) / 3
    )
    assert len(result.chains) == config.n_chains
    rebuilt = _pair_means(
        3, [_pair_distances(c.boundaries) for c in result.chains]
    )
    assert rebuilt == pytest.approx(result.pair_distances)
    # Without recording, the estimate is unchanged and no chains are kept.
    plain = estimate_distance(config)
    assert plain.chains == ()
    assert plain.pair_distances == result.pair_distances


def test_pair_means_satisfy_the_triangle_inequality():
    rng = random.Random(0)
    for n in (3, 5, 8):
        scores = [
            _pair_distances(tuple(rng.randint(1, 9) for _ in range(n)))
            for _ in range(50)
        ]
        matrix = to_matrix(_pair_means(n, scores), n)
        assert triangle_violations(matrix) == 0


@pytest.mark.parametrize(
    ("config", "expected"),
    [
        (configs.ADJUSTMENT_01_A_VS_B, 1 / 2),
        (configs.ADJUSTMENT_02_SHARED_CONFOUNDING, 1 / 3),
    ],
)
def test_exact_chain_distance_reproduces_known_presets(config, expected):
    edges = config.optional_edges
    table = hiprof_table(
        config.graph, config.target, config.formulas, edges, 1e-14
    )
    exact = exact_distances(table, len(edges))
    assert exact.chain_binary[0, 1] == pytest.approx(expected)
    assert exact.chain_linear[0, 1] == pytest.approx(expected)
    assert exact.nonmonotone_chains == exact.nonmonotone_cells == 0


def test_exact_counts_monotonicity_violations():
    # Formula 1 is invalid with edge 0 alone but valid again with both.
    table = {
        0b00: (True, True),
        0b01: (True, False),
        0b10: (True, True),
        0b11: (True, True),
    }
    exact = exact_distances(table, 2)
    assert exact.nonmonotone_cells == 1
    assert exact.nonmonotone_chains == 1
    # Binary search misses the violation, the linear scan sees it.
    assert exact.chain_binary[0, 1] != exact.chain_linear[0, 1]


def test_graph_jaccard_counts_each_subgraph_once():
    table = {mask: (True, mask == 0) for mask in range(4)}
    exact = exact_distances(table, 2)
    assert exact.graph[0, 1] == pytest.approx(3 / 4)
    assert set(exact.chain_binary) == set(combinations(range(2), 2))
