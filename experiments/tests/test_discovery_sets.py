"""Tests of library procedures whose roles are sets of variables."""

from __future__ import annotations

import random
from typing import Any

import pytest
from id_formulas.discovered import runner, set_bindings
from id_formulas.exceptions import EnumerationLimitError
from id_formulas.expressions import render
from id_formulas.graph import DAG

from discovery.loop.criterion_lang import holds_condition
from discovery.loop.library import procedure


def _d(x: str, z: str, s: str = "", under: str = "") -> dict[str, Any]:
    return {
        "op": "dsep",
        "bar": [],
        "under": list(under),
        "x": list(x),
        "z": list(z),
        "s": list(s),
    }


def _anc(u: str, v: str) -> dict[str, Any]:
    return {"op": "anc", "bar": [], "under": [], "u": u, "v": v}


def _any(*args: dict[str, Any]) -> dict[str, Any]:
    return {"op": "or", "args": list(args)}


def _all(*args: dict[str, Any]) -> dict[str, Any]:
    return {"op": "and", "args": list(args)}


# sum_{a,b} P(a | b, t) P(b) P(y | a, b): the case in which T affects Y but
# not B
RECORD: dict[str, Any] = {
    "id": "discovered_test_sets",
    "name": "test",
    "term": {
        "summed": ["A", "B"],
        "factors": [["A", ["B", "T"]], ["B", []], ["Y", ["A", "B"]]],
    },
    "sets": True,
    "criterion": _all(
        _anc("t", "y"),
        {"op": "not", "arg": _anc("t", "b")},
        _d("t", "a", "b", under="t"),
        _d("t", "y", "ab"),
    ),
    "drops": [
        _any(_d("t", "c", "ab"), _d("y", "c", "ab")),
        _any(
            _all(_d("t", "c", "ab"), _d("t", "c", "b")),
            _all(_d("t", "c", "b"), _d("y", "c", "ab")),
        ),
    ],
    "rendered": "",
    "theorems": {"sufficient": "proved", "necessary": "proved"},
}
GRAPH = DAG(
    [
        ("T", "M1"),
        ("T", "M2"),
        ("X1", "T"),
        ("X2", "T"),
        ("X1", "M1"),
        ("X2", "M2"),
        ("M1", "Y"),
        ("M2", "Y"),
        ("X1", "Y"),
        ("X2", "Y"),
    ]
)


def _run(record: dict[str, Any], graph: Any, **limits: Any) -> Any:
    return runner(procedure(record))(graph, "T", "Y", False, limits)


def test_set_bindings_are_all_disjoint_nonempty_choices() -> None:
    found = list(set_bindings("UVWX", "AB"))
    assert len(found) == 3**4 - 2 * 2**4 + 1
    keys = {(b["A"], b["B"]) for b in found}
    assert len(keys) == len(found)
    assert all(a and b and not set(a) & set(b) for a, b in keys)
    assert [len(b["A"]) for b in set_bindings("UV", "A")] == [1, 1, 2]


def test_procedure_returns_the_formulas_of_all_admissible_sets() -> None:
    found, meta = _run(RECORD, GRAPH)
    assert [render(e) for e, _ in found] == [
        "Σ_{m1, m2, x1, x2} P(m1, m2 | t, x1, x2) P(x1, x2) "
        "P(y | m1, m2, x1, x2)"
    ]
    assert found[0][1].details["binding"] == {
        "A": ("M1", "M2"),
        "B": ("X1", "X2"),
    }
    assert meta == ("discovered_test_sets", {"formulas": 1})


def test_single_variables_are_unchanged_without_sets() -> None:
    graph = DAG([("T", "M"), ("X", "T"), ("X", "M"), ("M", "Y"), ("X", "Y")])
    single = {k: v for k, v in RECORD.items() if k not in ("sets", "drops")}
    one, _ = _run(single, graph)
    sets, _ = _run(RECORD, graph)
    assert [e for e, _ in one] == [e for e, _ in sets]
    assert one[0][1].details["binding"] == {"A": "M", "B": "X"}
    assert _run(single, GRAPH)[0] == []


def test_too_many_variables_are_refused() -> None:
    with pytest.raises(EnumerationLimitError):
        _run(RECORD, GRAPH, max_eligible=3)
    assert len(_run(RECORD, GRAPH, max_eligible=None)[0]) == 1


def test_known_answers_do_not_change_the_condition() -> None:
    rng = random.Random(0)
    nodes = ["T", "Y", "V1", "V2", "V3", "V4"]
    held = 0
    for _ in range(30):
        order = rng.sample(nodes, len(nodes))
        parents = {
            v: frozenset(u for u in order[:i] if rng.random() < 0.4)
            for i, v in enumerate(order)
        }
        known: dict[Any, bool] = {}
        for sets in set_bindings(nodes[2:], "ab"):
            binding = {"t": ("T",), "y": ("Y",), **sets}
            alone = holds_condition(RECORD, parents, binding)
            assert holds_condition(RECORD, parents, binding, known) == alone
            held += alone
    assert held
