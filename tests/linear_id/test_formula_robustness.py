"""Errors of formulas when the assumed graph is wrong."""

from __future__ import annotations

import itertools

import numpy as np
import pytest

from experiments.linear_id_nontrivial import formula_robustness as r
from experiments.linear_id_nontrivial.misspecification import classical
from linear_id.admg import ADMG

NODES = ("A", "B", "T", "Y")


def _graph(directed: str, bidirected: str = "") -> ADMG:
    return ADMG.from_key(NODES, f"{directed}|{bidirected}")


def _models(g: ADMG, draws: int = 5) -> tuple[np.ndarray, np.ndarray]:
    pa = r.parents(g.directed, g.bidirected)
    return r.models(pa, 1.5, draws, np.random.default_rng(1))


def test_true_graphs_correct_one_mistake() -> None:
    g = _graph("A>T,A>Y,B>Y,T>Y")
    found = r.true_graphs(g)
    kinds = [kind for kind, _ in found]
    # Every pair can have a hidden cause.
    assert kinds.count(0) == 6
    # A-B and B-T are the pairs without a directed edge, in both directions.
    assert kinds.count(1) == 4
    # T>Y keeps its direction, and Y>A would make Y a cause of T.
    assert [pa for kind, pa in found if kind == 2] == [
        r.parents([("T", "A"), ("A", "Y"), ("B", "Y"), ("T", "Y")], []),
        r.parents([("A", "T"), ("A", "Y"), ("Y", "B"), ("T", "Y")], []),
    ]


def test_effect_agrees_with_adjustment_by_hand() -> None:
    law, effect = _models(_graph("A>B,A>T,A>Y,B>Y,T>B,T>Y"))
    for p, value in zip(law, effect, strict=True):
        by_hand = 0.0
        for t, a in itertools.product((0, 1), repeat=2):
            given = p[t, :, a].sum()
            by_hand += (
                (2 * t - 1) * p[:, :, a].sum() * p[t, 1, a].sum() / given
            )
        assert value == pytest.approx(by_hand)


def test_effect_with_a_hidden_cause_agrees_with_front_door() -> None:
    law, effect = _models(_graph("A>Y,T>A", "T-Y"))
    assert law.sum(axis=(1, 2, 3, 4)) == pytest.approx(np.ones(5))
    front = classical()["front-door"][0]
    naive = classical()["back-door"][0]
    assert r.contrast(front, law) == pytest.approx(effect)
    assert np.abs(r.contrast(naive, law) - effect).max() > 1e-3


def test_only_a_violated_independence_is_detected() -> None:
    assumed = _graph("A>T,T>Y")
    claims = r.independences(r.parents(assumed.directed, ()))
    assert ("Y", "A", frozenset({"T"})) in claims
    assert ("Y", "A", frozenset()) not in claims
    law, _ = _models(assumed)
    assert not r.detected(law, claims).any()
    pa = r.parents([("A", "T"), ("A", "Y"), ("T", "Y")], ())
    law, _ = r.models(pa, 6.0, 200, np.random.default_rng(1))
    assert r.detected(law, claims).mean() > 0.5


def test_ratio_weights_the_mistakes_equally() -> None:
    cases = np.array([100.0, 1.0, 0.0])
    total = np.array([100.0, 3.0, 0.0])
    base = np.array([100.0, 1.0, 0.0])
    assert r.ratio(total, base, cases) == pytest.approx(2.0)


def test_orbits_join_a_graph_and_its_swap() -> None:
    graphs = {
        3: _graph("A>T,T>Y", "B-Y"),
        5: _graph("B>T,T>Y", "A-Y"),
        7: _graph("T>Y"),
    }
    assert r.orbits(graphs) == {3: 3, 5: 3, 7: 7}


def test_head_to_head_uses_the_shared_graphs() -> None:
    front = classical()["front-door"][0].to_dict()
    back = classical()["back-door"][1].to_dict()
    formulas = [
        r.Formula(front, (1,), frozenset({0, 1}), shapes={"99"}),
        r.Formula(
            back, (2,), frozenset({1}), frozenset({1}), label="back-door"
        ),
    ]
    formulas[0].returned = frozenset({0})
    one = np.ones(3)
    pool = {
        0: (one, {0: 9 * one}),
        1: (one, {0: one, 1: 2 * one}),
    }
    found = r.head_to_head(0, formulas, pool)
    assert found == {"back-door": {"ratio": 0.5, "graphs": 1}}
    # On graph 0 the formula is itself returned, so it beats nothing.
    assert r.wins(formulas, pool) == {1: ["99"]}
