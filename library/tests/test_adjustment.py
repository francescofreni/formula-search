"""Complete adjustment (Shpitser et al., 2010; Perković et al., 2018)."""

from itertools import combinations

import pytest

from causalforge import (
    DAG,
    EnumerationLimitError,
    InvalidQueryError,
    adjustment_expression,
    analyze_adjustment,
    causal_nodes,
    enumerate_adjustment_sets,
    enumerate_backdoor_sets,
    forbidden_set,
    identify,
    proper_backdoor_graph,
    satisfies_adjustment,
    satisfies_adjustment_by_paths,
)
from causalforge.numeric import CausalBayesNet, evaluate, random_dag


def sets(*zs):
    return [frozenset(z) for z in zs]


M_BIAS = DAG([("A", "T"), ("A", "M"), ("B", "M"), ("B", "Y"), ("T", "Y")])
# W is a child of T that is not on a causal path to Y.
SIDE_CHILD = DAG([("Z", "T"), ("Z", "Y"), ("T", "Y"), ("T", "W")])


def test_side_child_of_treatment_is_allowed():
    assert causal_nodes(SIDE_CHILD, "T", "Y") == {"Y"}
    assert forbidden_set(SIDE_CHILD, "T", "Y") == {"T", "Y"}
    assert enumerate_adjustment_sets(SIDE_CHILD, "T", "Y") == sets({"Z"}, {"W", "Z"})
    assert enumerate_backdoor_sets(SIDE_CHILD, "T", "Y") == sets({"Z"})
    a = analyze_adjustment(SIDE_CHILD, "T", "Y")
    by_set = {frozenset(d.details["adjustment_set"]): d for _, d in a.formulas}
    assert by_set[frozenset({"Z"})].details["is_backdoor_set"] is True
    assert by_set[frozenset({"W", "Z"})].details["is_backdoor_set"] is False
    assert all(d.passed for d in by_set.values())


def test_mediator_and_its_descendants_are_forbidden():
    g = DAG([("T", "M"), ("M", "Y"), ("M", "D")])
    assert causal_nodes(g, "T", "Y") == {"M", "Y"}
    assert forbidden_set(g, "T", "Y") == {"T", "M", "Y", "D"}
    assert enumerate_adjustment_sets(g, "T", "Y") == sets(set())
    assert not satisfies_adjustment(g, "T", "Y", {"M"})
    assert not satisfies_adjustment_by_paths(g, "T", "Y", {"D"})


def test_m_bias_matches_backdoor():
    assert enumerate_adjustment_sets(M_BIAS, "T", "Y") == enumerate_backdoor_sets(M_BIAS, "T", "Y")
    assert not satisfies_adjustment(M_BIAS, "T", "Y", {"M"})


def test_proper_backdoor_graph_removes_only_first_causal_edges():
    g = DAG([("T", "M"), ("M", "Y"), ("T", "W")])
    assert proper_backdoor_graph(g, "T", "Y").edges == (("M", "Y"), ("T", "W"))


def test_no_causal_path_uses_whole_graph():
    g = DAG([("Y", "T"), ("Z", "T"), ("Z", "Y")])
    assert causal_nodes(g, "T", "Y") == frozenset()
    assert enumerate_adjustment_sets(g, "T", "Y") == []


def test_candidate_validation_and_guard():
    with pytest.raises(InvalidQueryError):
        satisfies_adjustment(M_BIAS, "T", "Y", {"T"})
    g = DAG([(f"C{i}", "Y") for i in range(5)] + [("T", "Y")])
    with pytest.raises(EnumerationLimitError):
        enumerate_adjustment_sets(g, "T", "Y", max_eligible=4)


# ------------------------------------------------------------------ independent brute force


def _brute_force_adjustment_sets(edges, nodes, t, y):
    """Shpitser et al.'s path definition, sharing no code with the library."""
    parents = {v: {a for a, b in edges if b == v} for v in nodes}
    children = {v: {b for a, b in edges if a == v} for v in nodes}

    def descendants(v):
        out, stack = set(), [v]
        while stack:
            for c in children[stack.pop()]:
                if c not in out:
                    out.add(c)
                    stack.append(c)
        return out

    def paths(cur, path):
        if cur == y:
            yield path
            return
        for w in sorted(parents[cur] | children[cur]):
            if w not in path:
                yield from paths(w, path + [w])

    all_paths = list(paths(t, [t]))
    directed = [p for p in all_paths if all(a in parents[b] for a, b in zip(p, p[1:]))]
    non_causal = [p for p in all_paths if p not in directed]
    on_causal = {v for p in directed for v in p[1:]}
    forb = set(on_causal) | {t}
    for v in on_causal:
        forb |= descendants(v)

    def blocked(path, z):
        for a, m, b in zip(path, path[1:], path[2:]):
            if a in parents[m] and b in parents[m]:
                if m not in z and not (descendants(m) & z):
                    return True
            elif m in z:
                return True
        return False

    others = [v for v in nodes if v not in (t, y)]
    return [
        frozenset(z)
        for k in range(len(others) + 1)
        for z in map(set, combinations(others, k))
        if not (z & forb) and all(blocked(p, z) for p in non_causal)
    ]


@pytest.mark.parametrize("seed", range(80))
def test_enumeration_complete_and_sound_on_random_graphs(seed):
    g = random_dag(3 + seed % 5, [0.3, 0.5, 0.7][seed % 3], seed=seed)
    nodes = list(g.nodes)
    for t, y in [(nodes[0], nodes[-1]), (nodes[-1], nodes[0]), (nodes[1], nodes[-1])]:
        if t == y:
            continue
        expected = _brute_force_adjustment_sets(g.edges, g.nodes, t, y)
        got = enumerate_adjustment_sets(g, t, y)
        assert sorted(map(sorted, got)) == sorted(map(sorted, expected))
        assert set(enumerate_backdoor_sets(g, t, y)) <= set(got)
        for z in got:
            assert satisfies_adjustment_by_paths(g, t, y, z)


# ------------------------------------------------------------------ numerical regression


@pytest.mark.parametrize("seed", range(25))
def test_every_adjustment_formula_matches_interventional(seed):
    g = random_dag(3 + seed % 4, 0.5, seed=100 + seed)
    t, y = g.nodes[0], g.nodes[-1]
    model = CausalBayesNet.random(g, 2, seed=seed)
    joint = model.joint()
    reg = identify(g, t, y, procedures=["complete_adjustment"])
    for rec in reg:
        for tv in (0, 1):
            truth = model.interventional(t, tv, y)
            for yv, p in truth.items():
                assert rec.evaluate(joint, tv, yv) == pytest.approx(p, abs=1e-10), rec.formula_display


def test_forbidden_set_fails_numerically():
    # Adjusting for the mediator M is forbidden and gives a wrong answer.
    g = DAG([("T", "M"), ("M", "Y"), ("Z", "T"), ("Z", "Y")])
    model = CausalBayesNet.random(g, seed=7)
    wrong = adjustment_expression("T", "Y", {"M", "Z"})
    truth = model.interventional("T", 1, "Y")[1]
    assert abs(evaluate(wrong, model.joint(), {"T": 1, "Y": 1}) - truth) > 1e-4
