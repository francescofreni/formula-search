"""Tests of the discovery loop on ADMGs: the clique realization of
criteria, graph JSON, the library and the oracle on ADMGs, discovered
procedures on ADMGs, and identities from the directed part."""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path
from typing import Any

import pytest
from id_formulas.admg import ADMG as Mixed
from id_formulas.api import identify
from id_formulas.discovered import PROCEDURE_RUNNERS, register
from id_formulas.expressions import Prob

from discovery.dag import Dag
from discovery.loop import criterion_lang, lean
from experiments.discovery_loop import __main__ as loop
from experiments.discovery_loop.checks import (
    binding,
    graph_from_json,
    graph_json,
    parents_of,
    realize,
)
from experiments.discovery_loop.library import procedure
from experiments.linear_id_nontrivial.__main__ import _Oracle
from linear_id import DiscreteModel, is_valid, latent_model, span_solve
from linear_id.admg import ADMG, admgs, latent_states
from linear_id.dictionary import factorization_terms, library_terms
from linear_id.factored import model_batch_at
from tests.discovery_loop.test_loop import BACKDOOR, BACKDOOR_TERM

BOW = Mixed(["T", "Y"], [("T", "Y")], [("T", "Y")])
FRONTDOOR = Mixed(["M", "T", "Y"], [("T", "M"), ("M", "Y")], [("T", "Y")])


def _per_edge(graph: ADMG) -> dict[str, frozenset[str]]:
    """The realization with one observed common parent per bidirected
    edge (used by the loop before the clique realization)."""
    nodes = list(graph.nodes)
    edges = list(graph.directed)
    for a, b in sorted(graph.bidirected):
        nodes.append(f"U{a}{b}")
        edges += [(f"U{a}{b}", a), (f"U{a}{b}", b)]
    return parents_of(nodes, edges)


def _random_atom(rng: random.Random, k: int) -> dict[str, Any]:
    roles = list(criterion_lang.ROLES[:k])

    def some() -> list[str]:
        return [r for r in roles if rng.random() < 0.4]

    if rng.random() < 0.2:
        u, v = rng.sample(roles, 2)
        return {"op": "anc", "bar": some(), "under": some(), "u": u, "v": v}
    x, z = rng.sample(roles, 2)
    s = [r for r in some() if r not in (x, z)]
    return {
        "op": "dsep",
        "bar": some(),
        "under": some(),
        "x": [x],
        "z": [z],
        "s": s,
    }


def test_clique_and_per_edge_realizations_agree() -> None:
    """Role m-separations and ancestry agree in every DAG with exogenous
    latents whose latent projection is the ADMG."""
    rng = random.Random(0)
    four = admgs(("T", "Y", "A", "B"))
    graphs = admgs(("T", "Y", "A")) + rng.sample(four, 1500)
    for graph in graphs:
        k = len(graph.nodes)
        roles = binding(k)
        clique, edge = realize(graph), _per_edge(graph)
        for _ in range(6):
            atom = _random_atom(rng, k)
            assert criterion_lang.holds(
                atom, clique, roles
            ) == criterion_lang.holds(atom, edge, roles), (graph.key(), atom)


def test_triangle_has_one_latent() -> None:
    graph = ADMG.from_key(("T", "Y", "A"), "|A-T,A-Y,T-Y")
    parents = realize(graph)
    latents = set(parents) - set(graph.nodes)
    assert len(latents) == 1
    assert all(parents[v] == frozenset(latents) for v in graph.nodes)


def test_graph_json_round_trip() -> None:
    graph = graph_from_json(
        ["T", "M", "Y"],
        [{"parent": "T", "child": "M"}, {"parent": "M", "child": "Y"}],
        [{"a": "Y", "b": "T"}],
    )
    assert graph == FRONTDOOR
    data = graph_json(graph)
    assert graph_from_json(**data) == graph
    dag = graph_from_json(["T", "Y"], [{"parent": "T", "child": "Y"}])
    assert dag.is_dag
    with pytest.raises(ValueError):
        graph_from_json(["T", "Y"], [{"parent": "T", "child": "Z"}])
    with pytest.raises(ValueError):
        graph_from_json(
            ["T", "Y"],
            [{"parent": "T", "child": "Y"}, {"parent": "Y", "child": "T"}],
        )


def test_library_terms_on_admgs() -> None:
    assert library_terms(BOW, "T", "Y") == []
    frontdoor = identify(
        FRONTDOOR, "T", "Y", procedures=["frontdoor_adjustment"]
    )
    expected = next(iter(frontdoor)).formula_ast
    found = {f.canonical_key() for f in library_terms(FRONTDOOR, "T", "Y")}
    assert expected.canonical_key() in found


def test_oracle_on_frontdoor_admg() -> None:
    oracle = _Oracle()
    frontdoor = next(
        iter(
            identify(FRONTDOOR, "T", "Y", procedures=["frontdoor_adjustment"])
        )
    ).formula_ast
    assert oracle.check(FRONTDOOR, frontdoor).valid
    naive = Prob(frozenset({"Y"}), frozenset({"T"}))
    assert not oracle.check(FRONTDOOR, naive).valid
    witness = oracle.refute(FRONTDOOR, naive)
    assert witness is not None
    model = latent_model(FRONTDOOR, latent_states=2)
    exact = model_batch_at(model, "T", "Y", 1, 1, [witness], None)
    value, ok = exact.points.evaluate(naive, {"T": 1, "Y": 1})
    assert ok[0] and value[0] != exact.theta[0]
    assert oracle.refute(FRONTDOOR, frontdoor) is None


def test_augmented_runner_on_admgs() -> None:
    record = {
        "id": "discovered_test_backdoor_admg",
        "name": "Σ_{a} P(a) P(y | a, t)",
        "term": BACKDOOR_TERM,
        "criterion": BACKDOOR,
        "rendered": criterion_lang.render(BACKDOOR),
        "theorems": {"sufficient": "proved", "necessary": "open"},
    }
    register(procedure(record))
    try:
        runner = PROCEDURE_RUNNERS[record["id"]]
        rng = random.Random(4)
        nodes = ["T", "Y", "V0", "V1"]
        returned = 0
        for _ in range(25):
            order = rng.sample(nodes, len(nodes))
            directed = [
                (a, b)
                for i, a in enumerate(order)
                for b in order[i + 1 :]
                if rng.random() < 0.4
            ]
            bidirected = [
                (a, b)
                for i, a in enumerate(nodes)
                for b in nodes[i + 1 :]
                if rng.random() < 0.25
            ]
            graph = Mixed(nodes, directed, bidirected)
            formulas, _ = runner(graph, "T", "Y", False, {})
            for expr, _derivation in formulas:
                returned += 1
                assert is_valid(graph, "T", "Y", 1, 1, expr).valid
        assert returned
    finally:
        PROCEDURE_RUNNERS.pop(record["id"])


def test_directed_part_identities_are_graph_free() -> None:
    nodes = ["T", "V0", "V1", "Y"]
    directed = Dag.build(nodes, [("T", "V0"), ("V0", "Y"), ("V1", "Y")])
    complete = Dag.build(
        nodes, [(a, b) for i, a in enumerate(nodes) for b in nodes[i + 1 :]]
    )
    terms, _ = factorization_terms(nodes, "T", "Y", 1, 2)
    terms = terms[:40]
    first = span_solve(DiscreteModel(directed), "T", "Y", 1, 1, terms)
    second = span_solve(DiscreteModel(complete), "T", "Y", 1, 1, terms)
    assert first.identities and first.identities == second.identities


def test_two_state_screen_decides_invalid_terms(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A witness with two-state latents rejects a formula without the
    check with more states; a valid formula gets that check exactly when
    two states do not decide validity on the graph."""
    import experiments.linear_id_nontrivial.__main__ as nontrivial

    calls: list[int] = []
    original = nontrivial.is_valid

    def counted(model: Any, *args: Any, **kwargs: Any) -> Any:
        calls.append(max((model.cards[u] for u in model.latent), default=0))
        return original(model, *args, **kwargs)

    monkeypatch.setattr(nontrivial, "is_valid", counted)
    oracle = _Oracle()
    naive = Prob(frozenset({"Y"}), frozenset({"T"}))
    assert not oracle.check(FRONTDOOR, naive).valid
    assert calls == [2]
    calls.clear()
    frontdoor = next(
        iter(
            identify(FRONTDOOR, "T", "Y", procedures=["frontdoor_adjustment"])
        )
    ).formula_ast
    assert oracle.check(FRONTDOOR, frontdoor).valid
    assert calls == [2]
    calls.clear()
    # Two latent states do not decide validity on this graph; three do.
    graph = nontrivial.small_graphs(["A", "B", "T", "Y"])[150]
    formula = next(
        f.formula_ast
        for f in identify(graph, "T", "Y", procedures=["id_projection"])
        if latent_states(f.formula_ast, graph, "T", "Y") > 2
    )
    assert latent_states(formula, graph, "T", "Y") == 3
    assert oracle.check(graph, formula).valid
    assert calls == [2, 3]


SHAPE_A = "Σ_{a} P(a | t) P(y | a)"
SHAPE_B = "Σ_{a} P(a) P(y | a, t)"
SHAPE_C = "Σ_{a} P(a | t) P(y | a, t)"


def _member(shape: str, variable: str) -> dict[str, Any]:
    return {
        "term": {},
        "formula": "",
        "shape": shape,
        "binding": {"A": variable},
    }


def _write_candidates(directory: Path) -> None:
    directory.mkdir()
    data = {
        "kind": "admg9",
        "nodes": ["T", "V0", "V1", "Y"],
        "edges": [["T", "V0"], ["V0", "Y"], ["V1", "Y"]],
        "bidirected": [["T", "V1"]],
        "classes": [
            {"members": [_member(SHAPE_A, "V0"), _member(SHAPE_B, "V1")]},
            {"members": [_member(SHAPE_A, "V1")]},
        ],
    }
    (directory / "candidates_admg9.json").write_text(json.dumps(data))


def test_evidence_from_step_one(tmp_path: Path) -> None:
    _write_candidates(tmp_path / "candidates")
    evidence = loop._evidence(tmp_path / "candidates", SHAPE_A)
    assert evidence[0] == {
        "nodes": ["T", "A", "V1", "Y"],
        "edges": [["T", "A"], ["A", "Y"], ["V1", "Y"]],
        "bidirected": [["T", "V1"]],
        "valid": True,
    }
    assert evidence[1]["bidirected"] == [["T", "A"]]
    assert len(loop._evidence(tmp_path / "candidates", SHAPE_A, 1)) == 1
    assert loop._evidence(None, SHAPE_A) == []
    prompt = loop.render_prompt(
        "conjecture",
        shape=SHAPE_A,
        roles="t = T, y = Y, a = A",
        evidence=json.dumps(evidence),
        history="(none)",
    )
    assert '"V1", "Y"' in prompt and "separating" not in prompt


def test_select_shapes(tmp_path: Path) -> None:
    tables = tmp_path / "tables"
    tables.mkdir()
    shapes = [{"shape": s} for s in (SHAPE_A, SHAPE_B, SHAPE_C)]
    (tables / "shapes.json").write_text(json.dumps(shapes))
    _write_candidates(tmp_path / "candidates")
    proved = tmp_path / "proved"
    (proved / "proofs").mkdir(parents=True)
    for i, directions in (
        (0, ["sufficient", "necessary"]),
        (1, ["sufficient"]),
    ):
        (proved / f"conjecture_{i:02d}.json").write_text(
            json.dumps({"shape": shapes[i]["shape"]})
        )
        for d in ("sufficient", "necessary"):
            status = "proved" if d in directions else "open"
            (proved / f"prove_{i:02d}_{d}.json").write_text(
                json.dumps({"status": status})
            )
        (proved / "proofs" / f"Shape{i:02d}_sufficient_01.lean").write_text("")
    out = tmp_path / "shapes"
    args = loop.argparse.Namespace(
        tables=tables,
        candidates=tmp_path / "candidates",
        kinds=["admg9"],
        proved=[proved],
        out=out,
    )
    loop.select_shapes(args)
    selection = json.loads((out / "selection.json").read_text())
    assert [(e["index"], e["status"]) for e in selection] == [
        (0, "reuse"),
        (1, "prove necessary"),
    ]
    assert selection[0]["classes"] == {"admg9": 2}
    assert (out / "prove_00_necessary.json").exists()
    assert (out / "prove_01_sufficient.json").exists()
    assert not (out / "prove_01_necessary.json").exists()
    assert (out / "proofs" / "Shape01_sufficient_01.lean").exists()
    args.kinds = ["other"]
    loop.select_shapes(args)
    assert json.loads((out / "selection.json").read_text()) == []


def test_augment_requires_both_directions(tmp_path: Path) -> None:
    out, library = tmp_path / "shapes", tmp_path / "library"
    out.mkdir()
    cases = {0: ("proved", 0), 1: ("open", 0), 2: (None, 0), 3: ("proved", 1)}
    for i, (necessary, false_negative) in cases.items():
        conjecture = {
            "index": i,
            "shape": f"shape {i}",
            "term": BACKDOOR_TERM,
            "criterion": BACKDOOR,
            "rendered": "back-door",
            "status": "exact",
            "falsification": {
                "false_positive": 0,
                "false_negative": false_negative,
            },
        }
        (out / f"conjecture_{i:02d}.json").write_text(json.dumps(conjecture))
        for direction, status in (
            ("sufficient", "proved"),
            ("necessary", necessary),
        ):
            if status is not None:
                (out / f"prove_{i:02d}_{direction}.json").write_text(
                    json.dumps({"status": status})
                )
    loop.augment(argparse.Namespace(out=out, library=library))
    assert [p.name for p in library.iterdir()] == ["discovered_shape00.json"]


@pytest.mark.parametrize("resumed", [False, True])
def test_prove_continues_earlier_attempts(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, resumed: bool
) -> None:
    prompts: list[str] = []

    def ask(log: Path, context: Any, role: str, prompt: str) -> Any:
        prompts.append(prompt)
        answer = {"imports": [], "body": "x", "notes": f"new {len(prompts)}"}
        return answer, {"call_id": f"{len(prompts):05d}_prove"}

    failed = lean.CheckResult("failed", problems=["compile"], log="message")
    monkeypatch.setattr(loop, "ask", ask)
    monkeypatch.setattr(lean, "check", lambda *a, **k: failed)
    conjecture = tmp_path / "conjecture_00.json"
    conjecture.write_text(
        json.dumps(
            {
                "index": 0,
                "shape": "s",
                "term": BACKDOOR_TERM,
                "criterion": BACKDOOR,
                "rendered": "back-door",
                "status": "exact",
                "answer": None,
            }
        )
    )
    earlier = tmp_path / "earlier.json"
    earlier.write_text(
        json.dumps(
            {
                "direction": "necessary",
                "attempts": [
                    {"result": failed.to_json(), "notes": "old notes"},
                    {"call": {"error": "no answer"}},
                ],
            }
        )
    )
    partial = tmp_path / "partial.lean"
    partial.write_text("-- partial")
    log = tmp_path / "log"
    loop.prove(
        argparse.Namespace(
            conjecture=conjecture,
            direction="necessary",
            rounds=2,
            out=tmp_path / "out",
            log=log,
            resume=earlier if resumed else None,
            start_body=partial if resumed else None,
        )
    )
    first, second = prompts
    assert ("old notes" in first) == resumed
    assert (str(log / loop.START_FILE) in first) == resumed
    assert ("Starting point:\n\n(none)" in first) != resumed
    assert "new 1" in second
    assert (str(log / "00001_prove" / "workdir") in second) == resumed
    if resumed:
        assert (log / loop.START_FILE).read_text() == "-- partial"
