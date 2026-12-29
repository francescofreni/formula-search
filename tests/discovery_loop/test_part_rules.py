"""Rules by which a variable leaves a role because of some part of a role."""

from __future__ import annotations

from typing import Any

import pytest

from discovery.loop import criterion_lang as cl
from discovery.loop import lean


def _dsep(x: str, z: str, s: str) -> dict[str, Any]:
    return {
        "op": "dsep",
        "bar": [],
        "under": [],
        "x": list(x),
        "z": list(z),
        "s": list(s),
    }


# c leaves when it is independent of t given b and some part d of a.
SOME = {"op": "some", "part": 0, "arg": _dsep("c", "t", "bd")}
RULE = {"op": "or", "args": [_dsep("y", "c", "ab"), SOME]}
EMPTIES = {**SOME, "empties": {"role": "b", "rule": _dsep("e", "t", "ad")}}
FALSE = {"op": "false"}
VIA = [
    {
        "parts": [],
        "when": {"op": "true"},
        "roles": [["a"], ["b"]],
        "then": {
            "shape": "x",
            "criterion": {"op": "true"},
            "drops": [FALSE, RULE],
        },
    }
]


def _graph(**parents: str) -> dict[str, frozenset[str]]:
    nodes = ("T", "Y", "A1", "A2", "B1", "C")
    return {
        v: frozenset(p for p in parents.get(v, "").split() if p) for v in nodes
    }


def _binding(**sets: tuple[str, ...]) -> dict[str, tuple[str, ...]]:
    return {"t": ("T",), "y": ("Y",), **sets}


def test_some_part_is_found_when_no_whole_role_works() -> None:
    # T -> A1 -> C needs A1, and T -> A2 <- C is opened by A2.
    graph = _graph(A1="T", C="A1", A2="T C")
    bound = _binding(a=("A1", "A2"), b=(), c=("C",))
    assert not cl.holds_sets(_dsep("c", "t", "ab"), graph, bound)
    assert not cl.holds_sets(_dsep("c", "t", "b"), graph, bound)
    assert cl.holds_sets(SOME, graph, bound)
    assert cl.holds_sets(RULE, graph, bound)


def test_the_other_role_must_be_emptied() -> None:
    bound = _binding(a=("A1",), b=("B1",), c=("C",))
    free = _graph(A1="T", C="A1")
    assert cl.holds_sets(EMPTIES, free, bound)
    child = _graph(A1="T", C="A1", B1="T")
    assert cl.holds_sets(SOME, child, bound)
    assert not cl.holds_sets(EMPTIES, child, bound)


def test_rules_about_parts_are_checked() -> None:
    cl.check_rule(RULE, 5)
    cl.check_rule(EMPTIES, 5)
    with pytest.raises(cl.CriterionError):
        cl.check(RULE, 5)  # not a criterion
    with pytest.raises(cl.CriterionError):
        cl.check_rule({**SOME, "part": 3}, 5)
    with pytest.raises(cl.CriterionError):
        cl.check_rule({"op": "not", "arg": SOME}, 5)


def test_lean_statement_uses_the_new_conditions() -> None:
    shape = lean.Shape(("A", "B"), (("Y", ("A", "B", "T")),))
    text = lean.header("X", shape, FALSE, drops=[FALSE, EMPTIES], via=VIA)
    assert f"import {lean.PART_MODULE}" in text
    assert "def D : Fin 2 → GraphCond 5" in text
    assert "GraphCond.someEmptied 0" in text
    assert "GraphCond.somePart 0" in text
    assert text.count("GraphCond.PrunedBy") == 2
    plain = lean.header("X", shape, FALSE, drops=[FALSE, FALSE], via=VIA[:0])
    assert lean.PART_MODULE not in plain
    with pytest.raises(ValueError):
        lean.header("X", shape, FALSE, drops=[FALSE, RULE])


def test_rendering_names_the_part() -> None:
    assert cl.render(SOME).startswith("(for some part D of A: ")
    assert "B can be emptied one variable E at a time" in cl.render(EMPTIES)


def test_a_nested_joint_removal_imports_its_module() -> None:
    joint = {
        "parts": [0, 1],
        "when": {"op": "true"},
        "role": "a",
        "rule": FALSE,
    }
    inner = {**VIA[0]["then"], "drops": [FALSE, FALSE], "joint": [joint]}
    plain = {**VIA[0]["then"], "drops": [FALSE, FALSE]}
    for then, needed in ((inner, True), (plain, False)):
        steps = [{**VIA[0], "then": then}]
        nested = [{**VIA[0], "then": {**plain, "via": steps}}]
        for via in (steps, nested):
            modules = lean._trusted(False, [FALSE, FALSE], None, via, ())
            assert (lean.JOINT_MODULE in modules) is needed


def test_a_joint_removal_can_be_about_some_part() -> None:
    some = {"op": "some", "part": 3, "arg": _dsep("e", "a", "btd")}
    shape = lean.Shape(("A", "B"), (("Y", ("A", "B", "T")),))
    drops = [FALSE, FALSE]
    via = [{**VIA[0], "then": {**VIA[0]["then"], "drops": drops}}]
    texts = []
    for when in (some, FALSE):
        joint = {"parts": [0, 1], "when": when, "role": "c", "rule": FALSE}
        texts.append(
            lean.header("X", shape, FALSE, drops=drops, via=via, joint=[joint])
        )
    by, plain = texts
    assert f"import {lean.JOINT_PART_MODULE}" in by
    assert "def WJ : GraphCond 6 := (GraphCond.somePart 3" in by
    assert "GraphCond.PrunedJointBy" in by
    assert lean.JOINT_PART_MODULE not in plain
    assert "def WJ : Crit 6" in plain
    assert "GraphCond.PrunedJointBy" not in plain


A_IS_NOT_EMPTY = {"op": "anc", "bar": [], "under": [], "u": "a", "v": "a"}
MOVES = [
    {
        "take": "one",
        "part": 0,
        "when": _dsep("t", "c", "b"),
        "roles": [["a"], ["b", "c"]],
    },
    {
        "take": "part",
        "part": 1,
        "when": _dsep("c", "b", "t"),
        "empties": [{"role": "a", "rule": _dsep("d", "c", "abt")}],
        "roles": [["a", "c"], ["b"]],
    },
]


def test_moves_change_roles_in_any_order() -> None:
    # a leaves only for b, and b can only be emptied by its own rule
    graph = {v: frozenset() for v in ("T", "Y", "A1", "A2", "B1")}
    graph["Y"] = frozenset({"A1"})
    empty = {"op": "not", "arg": A_IS_NOT_EMPTY}
    leaves = _dsep("a", "c", "t")
    condition = {"criterion": empty, "drops": [FALSE, leaves]}
    sets = {"t": ("T",), "y": ("Y",), "a": ("A1", "A2"), "b": ("B1",)}
    assert not cl.holds_condition(condition, graph, sets)
    moves = {**condition, "moves": MOVES[:1]}
    assert cl.holds_condition(moves, graph, sets)
    graph["A2"] = frozenset({"T"})
    assert not cl.holds_condition(moves, graph, sets)
    back = {**condition, "criterion": FALSE, "moves": MOVES}
    assert not cl.holds_condition(back, graph, sets)


def test_malformed_moves_are_rejected() -> None:
    for step in MOVES:
        cl.check_move(step, 4)
    one, part = MOVES
    for bad in (
        {**one, "take": "all"},
        {**one, "roles": [["a"], ["b"]]},
        {**one, "part": 2},
        {**one, "empties": part["empties"]},
    ):
        with pytest.raises(cl.CriterionError):
            cl.check_move(bad, 4)


def test_lean_statement_with_moves() -> None:
    shape = lean.Shape(("A", "B"), (("Y", ("A", "B", "T")),))
    drops = [FALSE, FALSE]
    then = {**VIA[0]["then"], "drops": drops}
    texts = [
        lean.header(
            "X", shape, FALSE, drops=drops, via=[{**VIA[0], "then": t}]
        )
        for t in ({**then, "moves": MOVES}, then)
    ]
    assert f"import {lean.MOVE_MODULE}" in texts[0]
    assert "GraphCond.PrunedMoves" in texts[0]
    assert "GraphMove.one 0 WM_1_1 ![[0], [1], [2], [3, 4]]" in texts[0]
    assert "GraphMove.part 1 WM_1_2 [(0, OM_1_2_1)]" in texts[0]
    assert lean.MOVE_MODULE not in texts[1]
    assert "PrunedMoves" not in texts[1]
