"""Tests of the discovery loop: criterion language, exact checks, the
augmented library, the Lean statement scan, and the conjecture step with a
fake reasoning model."""

from __future__ import annotations

import json
import random
from pathlib import Path
from typing import Any

import pytest
from id_formulas.discovered import PROCEDURE_RUNNERS

from discovery.criterion import GraphView
from discovery.dag import Dag
from discovery.loop import criterion_lang, lean
from experiments.discovery_loop import __main__ as loop
from experiments.discovery_loop.checks import Table, parents_of, stretch
from experiments.discovery_loop.library import procedure
from experiments.linear_id_nontrivial.terms import Term
from linear_id import DiscreteModel
from linear_id.admg import admgs, oracle_for, validity_table
from linear_id.dictionary import library_terms
from linear_id.oracle import is_valid

BACKDOOR = {
    "op": "and",
    "args": [
        {
            "op": "dsep",
            "bar": ["t"],
            "under": [],
            "x": ["a"],
            "z": ["t"],
            "s": [],
        },
        {
            "op": "dsep",
            "bar": [],
            "under": ["t"],
            "x": ["y"],
            "z": ["t"],
            "s": ["a"],
        },
    ],
}
BACKDOOR_TERM = {"summed": ["A"], "factors": [["A", []], ["Y", ["A", "T"]]]}


def _random_dag(rng: random.Random, n: int) -> Dag:
    nodes = [f"V{i}" for i in range(n)]
    edges = [
        (a, b)
        for i, a in enumerate(nodes)
        for b in nodes[i + 1 :]
        if rng.random() < 0.35
    ]
    return Dag.build(nodes, edges)


def test_d_separation_matches_graph_view() -> None:
    rng = random.Random(1)
    for _ in range(200):
        dag = _random_dag(rng, 6)
        view = GraphView(dag)
        parents = parents_of(dag.nodes, dag.edges)
        x, z, *rest = rng.sample(dag.nodes, 4)
        s = [v for v in rest if rng.random() < 0.5]
        assert criterion_lang.d_separated(parents, [x], [z], s) == (
            view.d_separated(x, z, s)
        )


def test_check_and_lean() -> None:
    criterion_lang.check(BACKDOOR, 3)
    with pytest.raises(criterion_lang.CriterionError):
        criterion_lang.check(BACKDOOR, 2)  # role a does not exist
    with pytest.raises(criterion_lang.CriterionError):
        criterion_lang.check({"op": "dsep", "x": ["t"]}, 3)
    assert criterion_lang.to_lean(BACKDOOR) == (
        "(.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], [0]⟩ [1] [0] [2]))"
    )


def _backdoor_table(path: Path) -> Table:
    term = Term.from_json(BACKDOOR_TERM)
    graphs = admgs(("T", "Y", "A"))
    formula = term.expr()
    table = validity_table(graphs, oracle_for(formula, "T", "Y"), formula)
    path.write_text(
        json.dumps(
            {
                "nodes": ["T", "Y", "A"],
                "shape": "Σ_{a} P(a) P(y | a, t)",
                "term": BACKDOOR_TERM,
                "table": {k: {"valid": e.valid} for k, e in table.items()},
            }
        )
    )
    return Table(path)


def test_backdoor_criterion_is_sufficient(tmp_path: Path) -> None:
    """The single-variable back-door criterion is sufficient on every ADMG
    over T, Y, A and stable on stretched realizations, but not necessary:
    with T -> A and T -> Y only, sum_a P(a) P(y | t, a) = P(y | t) is
    valid although A is a descendant of T."""
    result = _backdoor_table(tmp_path / "table.json").falsify(BACKDOOR)
    assert result.graphs == 200
    assert result.sufficient, result.summary()
    assert {r["admg"] for r in result.false_negative} >= {"T>A,T>Y|"}


def test_stretch_keeps_role_separations() -> None:
    rng = random.Random(3)
    graph = admgs(("T", "Y", "A"))[-1]
    parents = stretch(graph, rng)
    assert {"T", "Y", "A"} <= set(parents)


def test_augmented_runner_returns_valid_formulas() -> None:
    record = {
        "id": "discovered_test_backdoor",
        "name": "Σ_{a} P(a) P(y | a, t)",
        "term": BACKDOOR_TERM,
        "criterion": BACKDOOR,
        "rendered": criterion_lang.render(BACKDOOR),
        "theorems": {"sufficient": "proved", "necessary": "open"},
    }
    from id_formulas.discovered import register

    register(procedure(record))
    try:
        dag = Dag.build(
            ["T", "Y", "V0", "V1"],
            [("V0", "T"), ("V0", "Y"), ("T", "Y"), ("V1", "Y")],
        )
        runner = PROCEDURE_RUNNERS[record["id"]]
        from id_formulas.graph import DAG

        formulas, _ = runner(DAG(dag.edges, dag.nodes), "T", "Y", False, {})
        assert formulas
        model = DiscreteModel(dag)
        for expr, _derivation in formulas:
            assert is_valid(model, "T", "Y", 1, 1, expr).valid
        assert library_terms(dag, "T", "Y")
    finally:
        PROCEDURE_RUNNERS.pop(record["id"])


def test_scan_and_header() -> None:
    assert lean.scan("theorem sufficient : True := by sorry") == ["sorry"]
    assert (
        lean.scan("-- sorry in a comment\ntheorem x : True := trivial") == []
    )
    assert "set_option debug.skipKernelTC" in lean.scan(
        "set_option debug.skipKernelTC true in theorem x : True := trivial"
    )
    text = lean.header(
        "Backdoor", lean.Shape.from_json(BACKDOOR_TERM), BACKDOOR
    )
    assert (
        "def F : Term (Fin 3) := { summed := {2}, factors := [(2, ∅), (1, {0, 2})] }"
        in text
    )


class _Fake:
    """A reasoning model that answers from a list."""

    def __init__(self, answers: list[dict[str, Any]]) -> None:
        self.answers = answers

    def run(self, role: str, prompt: str) -> Any:
        from discovery.codex import Reply, Usage

        assert role == "conjecture" and "Σ_{a} P(a) P(y | a, t)" in prompt
        return Reply(
            f"{len(self.answers):05d}_{role}",
            self.answers.pop(0),
            Usage(),
            0.0,
            1,
        )


def _answer(crit: dict[str, Any]) -> dict[str, Any]:
    return {
        "criterion": json.dumps(crit),
        "kind": "necessary_and_sufficient",
        "derivations": [],
        "counterexamples": [],
        "rationale": "",
    }


def test_conjecture_rejects_then_accepts(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _backdoor_table(tmp_path / "table_00.json")
    fake = _Fake(
        [_answer({"op": "true"}), _answer(BACKDOOR), _answer(BACKDOOR)]
    )
    monkeypatch.setattr(loop, "client", lambda log, context: fake)
    args = loop.argparse.Namespace(
        tables=tmp_path,
        shape=0,
        candidates=None,
        evidence=None,
        rounds=3,
        out=tmp_path / "out",
        log=tmp_path / "log",
    )
    loop.conjecture(args)
    data = json.loads((tmp_path / "out" / "conjecture_00.json").read_text())
    assert data["status"] == "sufficient"
    assert len(data["rounds"]) == 3
    assert data["rounds"][0]["falsification"]["false_positive"] > 0


def test_body_prefers_workdir_file(tmp_path: Path) -> None:
    from experiments.discovery_loop.__main__ import BODY_FILE, _body

    call = {"call_id": "00001_prove"}
    answer = {"body": "short", "imports": [], "notes": ""}
    assert _body(tmp_path, call, answer) == "short"
    workdir = tmp_path / "00001_prove" / "workdir"
    workdir.mkdir(parents=True)
    (workdir / BODY_FILE).write_text("theorem necessary : True := trivial")
    assert _body(tmp_path, call, answer).startswith("theorem necessary")


def test_graph_nodes_keeps_isolated_node() -> None:
    from experiments.discovery_loop.__main__ import graph_nodes

    data = {
        "edges": [["T", "V1"], ["V1", "Y"]],
        "classes": [
            {
                "members": [
                    {
                        "term": {
                            "summed": ["V0", "V1"],
                            "factors": [
                                ["V0", ["T"]],
                                ["V1", ["V0"]],
                                ["Y", ["T", "V1"]],
                            ],
                        }
                    }
                ]
            }
        ],
    }
    assert graph_nodes(data) == ["T", "V0", "V1", "Y"]
