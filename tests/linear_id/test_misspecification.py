"""Errors of one edge and the formulas that survive them."""

from __future__ import annotations

from id_formulas.expressions import render

from experiments.linear_id_nontrivial import misspecification as m
from linear_id.admg import ADMG

NODES = ("A", "B", "T", "Y")


def _graph(directed: str, bidirected: str = "") -> ADMG:
    return ADMG.from_key(NODES, f"{directed}|{bidirected}")


def test_errors_name_what_the_assumed_graph_gets_wrong() -> None:
    graphs = {
        0: _graph("T>Y"),
        1: _graph("A>T,T>Y"),
        2: _graph("T>A,T>Y"),
        3: _graph("T>Y", "T-Y"),
    }
    assert set(m.errors(graphs)) == {
        ("missing", 0, 1),
        ("missing", 0, 2),
        ("missing", 0, 3),
        ("extra", 1, 0),
        ("extra", 2, 0),
        ("extra", 3, 0),
        ("reversed", 1, 2),
        ("reversed", 2, 1),
    }


def test_survivor_is_one_formula_valid_on_both_graphs() -> None:
    pairs = [("missing", 0, 1), ("missing", 0, 2), ("missing", 1, 2)]
    sets = [frozenset({0, 1}), frozenset({2})]
    assert m.survivors(pairs, sets, sets) == [True, False, False]
    # A formula that is valid but not given on the assumed graph is no help.
    given = [frozenset({1}), frozenset({2})]
    assert m.survivors(pairs, given, sets) == [False, False, False]


def test_uncovered_needs_one_formula_for_all_graphs() -> None:
    valid = {(1,): frozenset({0, 1}), (2,): frozenset({1, 2})}
    existing = [frozenset({0, 1, 3}), frozenset({2})]
    assert m.uncovered(valid, existing) == [(2,)]


def test_validity_of_the_classical_formulas() -> None:
    graphs = {
        0: _graph("T>A,A>Y"),
        1: _graph("A>Y,T>A", "T-Y"),
        2: _graph("A>T,A>Y,T>Y"),
        3: _graph("A>T,A>Y,T>Y", "T-Y"),
    }
    m._GRAPHS.clear()
    m._set_graphs(graphs)
    named = m.classical()
    found = {
        render(e): m._valid_on(e.to_dict())
        for e in (*named["back-door"], *named["front-door"])
    }
    m._GRAPHS.clear()
    assert found["P(y | t)"] == [0]
    assert found["Σ_{a} P(a) P(y | a, t)"] == [2]
    assert found["Σ_{a} P(a | t) [Σ_{t'} P(t') P(y | a, t')]"] == [0, 1]
