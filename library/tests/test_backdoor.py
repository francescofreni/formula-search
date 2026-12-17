from itertools import combinations

import pytest

from causalforge import (
    DAG,
    EnumerationLimitError,
    InvalidQueryError,
    Prob,
    adjustment_expression,
    analyze_backdoor,
    eligible_covariates,
    enumerate_backdoor_sets,
    satisfies_backdoor,
    satisfies_backdoor_by_paths,
)
from causalforge.numeric import random_dag


def sets(*zs):
    return [frozenset(z) for z in zs]


M_BIAS = DAG([("A", "T"), ("A", "M"), ("B", "M"), ("B", "Y"), ("T", "Y")])


def test_confounder_example():
    g = DAG([("Z", "T"), ("Z", "Y"), ("T", "Y")])
    assert enumerate_backdoor_sets(g, "T", "Y") == sets({"Z"})


def test_mediator_example_only_empty_set():
    g = DAG([("T", "M"), ("M", "Y")])
    assert eligible_covariates(g, "T", "Y") == ()
    assert enumerate_backdoor_sets(g, "T", "Y") == sets(set())


def test_reverse_edge_example_has_no_backdoor_set():
    g = DAG([("Y", "T")])
    assert eligible_covariates(g, "T", "Y") == ()
    assert enumerate_backdoor_sets(g, "T", "Y") == []


def test_all_sets_not_only_minimal():
    # Z1 confounds; Z2 is a cause of Y only, so it may be added freely.
    g = DAG([("Z1", "T"), ("Z1", "Y"), ("Z2", "Y"), ("T", "Y")])
    assert enumerate_backdoor_sets(g, "T", "Y") == sets({"Z1"}, {"Z1", "Z2"})
    a = analyze_backdoor(g, "T", "Y")
    minimal = {frozenset(d.details["adjustment_set"]): d.details["minimal"] for _, d in a.formulas}
    assert minimal == {frozenset({"Z1"}): True, frozenset({"Z1", "Z2"}): False}


def test_m_bias_collider_alone_is_invalid():
    valid = enumerate_backdoor_sets(M_BIAS, "T", "Y")
    assert valid == sets(set(), {"A"}, {"B"}, {"A", "B"}, {"A", "M"}, {"B", "M"}, {"A", "B", "M"})
    assert frozenset({"M"}) not in valid
    assert not satisfies_backdoor(M_BIAS, "T", "Y", {"M"})


def test_descendants_of_treatment_excluded():
    # W is a descendant of T that would otherwise block nothing harmful.
    g = DAG([("Z", "T"), ("Z", "Y"), ("T", "Y"), ("T", "W")])
    assert eligible_covariates(g, "T", "Y") == ("Z",)
    assert not satisfies_backdoor(g, "T", "Y", {"Z", "W"})
    assert not satisfies_backdoor_by_paths(g, "T", "Y", {"Z", "W"})


def test_adjustment_expression_shapes():
    assert adjustment_expression("T", "Y", set()) == Prob("Y", "T")
    e = adjustment_expression("T", "Y", {"A", "B"})
    assert e.free_variables() == {"T", "Y"} and e.bound_variables() == {"A", "B"}


def test_candidate_validation():
    with pytest.raises(InvalidQueryError):
        satisfies_backdoor(M_BIAS, "T", "Y", {"T"})
    with pytest.raises(InvalidQueryError):
        satisfies_backdoor(M_BIAS, "T", "Y", {"Q"})


def test_enumeration_guard():
    g = DAG([(f"C{i}", "Y") for i in range(5)] + [("T", "Y")])
    with pytest.raises(EnumerationLimitError):
        enumerate_backdoor_sets(g, "T", "Y", max_eligible=4)
    assert len(enumerate_backdoor_sets(g, "T", "Y", max_eligible=None)) == 2**5


def test_derivation_lists_blocking_node_per_path():
    a = analyze_backdoor(M_BIAS, "T", "Y")
    assert a.backdoor_paths == [("T", "A", "M", "B", "Y")]
    by_set = {frozenset(d.details["adjustment_set"]): d for _, d in a.formulas}
    assert by_set[frozenset()].details["backdoor_paths"][0]["blocked_at"] == "M"
    assert by_set[frozenset({"A", "M"})].details["backdoor_paths"][0]["blocked_at"] == "A"
    assert all(d.passed for d in by_set.values())


# ------------------------------------------------------------------ independent brute force


def _brute_force_backdoor_sets(edges, nodes, t, y):
    """Back-door sets straight from Pearl's definition, sharing no code with the library."""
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

    backdoor = [p for start in parents[t] for p in paths(start, [t, start])]

    def blocked(path, z):
        for a, m, b in zip(path, path[1:], path[2:]):
            if a in parents[m] and b in parents[m]:
                if m not in z and not (descendants(m) & z):
                    return True
            elif m in z:
                return True
        return False

    de_t = descendants(t)
    others = [v for v in nodes if v not in (t, y)]
    valid = []
    for k in range(len(others) + 1):
        for z in map(set, combinations(others, k)):
            if not (z & de_t) and all(blocked(p, z) for p in backdoor):
                valid.append(frozenset(z))
    return valid


@pytest.mark.parametrize("seed", range(80))
def test_enumeration_complete_and_sound_on_random_graphs(seed):
    g = random_dag(3 + seed % 5, [0.3, 0.5, 0.7][seed % 3], seed=seed)
    nodes = list(g.nodes)
    for t, y in [(nodes[0], nodes[-1]), (nodes[-1], nodes[0]), (nodes[1], nodes[-1])]:
        if t == y:
            continue
        expected = _brute_force_backdoor_sets(g.edges, g.nodes, t, y)
        got = enumerate_backdoor_sets(g, t, y)
        assert sorted(map(sorted, got)) == sorted(map(sorted, expected))
        for z in got:
            assert satisfies_backdoor_by_paths(g, t, y, z)
