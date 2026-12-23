"""Tests of shapes with nested sums and ratios in the discovery loop."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import pytest
from id_formulas.admg import ADMG
from id_formulas.discovered import PROCEDURE_RUNNERS, register
from id_formulas.expressions import from_dict, normalize, rename, render

from discovery.loop import lean
from experiments.discovery_loop import __main__ as loop
from experiments.discovery_loop.library import procedure
from experiments.linear_id_nontrivial.__main__ import _Oracle
from experiments.linear_id_nontrivial.main_test import _role_form, uncovered
from experiments.linear_id_nontrivial.terms import formula, summed_roles
from linear_id.admg import admgs, oracle_for, validity_table
from linear_id.states import deciding_states


def _p(target: str, *given: str) -> dict[str, Any]:
    return {"type": "prob", "target": [target], "given": list(given)}


def _sum(over: str, *factors: dict[str, Any]) -> dict[str, Any]:
    body = (
        factors[0]
        if len(factors) == 1
        else {"type": "product", "factors": list(factors)}
    )
    return {"type": "sum", "over": list(over), "body": body}


# sum_a P(a | t) sum_{t'} P(t') P(y | a, t')
FRONTDOOR = _sum("A", _p("A", "T"), _sum("T", _p("T"), _p("Y", "A", "T")))
# sum_b P(b) P(t | a, b) P(y | a, b, t), normalized over y, averaged by P(a | t)
_Q = _sum("B", _p("B"), _p("T", "A", "B"), _p("Y", "A", "B", "T"))
NAPKIN = _sum(
    "A",
    _p("A", "T"),
    {"type": "ratio", "numerator": _Q, "denominator": _sum("Y", _Q)},
)


def test_formula_round_trip_and_renaming() -> None:
    for data in (FRONTDOOR, NAPKIN):
        expr = formula(data)
        assert from_dict(expr.to_dict()) == expr
        there = rename(expr, {"A": "V", "B": "W"})
        assert rename(there, {"V": "A", "W": "B"}) == expr
    assert summed_roles(FRONTDOOR) == ["A"]
    assert summed_roles(NAPKIN) == ["A", "B"]


def test_role_form_is_the_shape() -> None:
    swapped = rename(formula(NAPKIN), {"A": "B", "B": "A"})
    text, roles, binding = _role_form(swapped)
    assert text == render(roles) == render(normalize(formula(NAPKIN)))
    assert binding == {"A": "B", "B": "A"}


def test_uncovered_needs_one_containing_set() -> None:
    valid = {"split": {1, 2}, "inside": {1}, "new": {9}}
    assert uncovered(valid, [{1, 3}, {2, 4}]) == ["split", "new"]


def test_lean_text_of_nested_formulas() -> None:
    shape = lean.shape_from_json(FRONTDOOR)
    assert isinstance(shape, lean.Nested) and shape.summed == ("A",)
    text = lean.header("X", shape, {"op": "true"})
    assert "import IdTheory.Formula" in text
    assert (
        "def F : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) "
        "(.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2})))))" in text
    )
    foot = lean.footer("X", "necessary", shape)
    assert "IdTheory.Formula.Necessary " in foot
    assert "IdTheory.Formula.NecessaryMixed " in foot
    assert "IdTheory.Formula.Necessary.mixed " in foot
    term = lean.shape_from_json(
        {"summed": ["A"], "factors": [["A", []], ["Y", ["A", "T"]]]}
    )
    assert isinstance(term, lean.Shape)
    assert "Formula" not in lean.header("X", term, {"op": "true"})
    assert "Formula" not in lean.footer("X", "necessary", term)


def test_unidentified_graphs_are_invalid() -> None:
    """On a graph where ID fails, a formula is invalid without a search over
    many hidden states."""
    expr = formula(FRONTDOOR)
    graphs = admgs(("T", "Y", "A"))
    table = validity_table(graphs, oracle_for(expr, "T", "Y"), expr)
    for graph in graphs:
        if deciding_states(graph.mixed(), "T", "Y") is None:
            assert not table[graph.key()].valid
    front = ADMG(["T", "Y", "A"], [("T", "A"), ("A", "Y")], [("T", "Y")])
    bow = ADMG(["T", "Y", "A"], [("T", "Y")], [("T", "Y")])
    assert _Oracle().check(front, expr).valid
    assert not _Oracle().check(bow, expr).valid


def test_library_returns_nested_formulas() -> None:
    record = {
        "id": "discovered_test_nested",
        "name": "front-door",
        "term": FRONTDOOR,
        "criterion": {
            "op": "dsep",
            "bar": [],
            "under": ["t"],
            "x": ["t"],
            "z": ["a"],
            "s": [],
        },
        "rendered": "",
        "theorems": {"sufficient": "proved", "necessary": "proved"},
    }
    register(procedure(record))
    try:
        graph = ADMG(["T", "Y", "M"], [("T", "M"), ("M", "Y")], [("T", "Y")])
        found, _ = PROCEDURE_RUNNERS[record["id"]](graph, "T", "Y", False, {})
    finally:
        PROCEDURE_RUNNERS.pop(record["id"])
    assert [render(e) for e, _ in found] == [
        "Σ_{m} P(m | t) [Σ_{t'} P(t') P(y | m, t')]"
    ]


def test_prove_prompt_states_the_nested_theorem(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    prompts: list[str] = []

    def ask(log: Path, context: Any, role: str, prompt: str) -> Any:
        prompts.append(prompt)
        return {"imports": [], "body": "x", "notes": ""}, {"call_id": "1"}

    monkeypatch.setattr(loop, "ask", ask)
    monkeypatch.setattr(
        lean, "check", lambda *a, **k: lean.CheckResult("proved")
    )
    conjecture = tmp_path / "conjecture_00.json"
    conjecture.write_text(
        json.dumps(
            {
                "index": 0,
                "shape": "s",
                "term": FRONTDOOR,
                "criterion": {"op": "true"},
                "rendered": "true",
                "status": "exact",
                "answer": None,
            }
        )
    )
    loop.prove(
        argparse.Namespace(
            conjecture=conjecture,
            direction="sufficient",
            rounds=1,
            out=tmp_path / "out",
            log=tmp_path / "log",
            resume=None,
            start_body=None,
        )
    )
    (prompt,) = prompts
    assert "theorem sufficient : Formula.Sufficient F C" in prompt
    assert "code/lean/IdTheory/Formula.lean" in prompt
    assert "def Sufficient {k : ℕ} (F : Formula (Fin (k + 2)))" in prompt
