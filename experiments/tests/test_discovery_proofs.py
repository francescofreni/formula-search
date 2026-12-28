"""Offline checks for Yahang's proof and library stages."""

import argparse
import json
from pathlib import Path
from typing import Any

import pytest
from id_formulas.discovered import registered

from discovery.loop import lean
from experiments._runner.storage import read_json, write_json
from experiments.discovery_loop import __main__ as loop
from experiments.discovery_loop.report import iteration
from formula_search.pipeline import PipelineInput, Problem, SearchMethod, run

BACKDOOR_SPEC = read_json(lean.PROJECT / "calibration/backdoor.json")
BACKDOOR_TERM = BACKDOOR_SPEC["term"]
BACKDOOR = BACKDOOR_SPEC["criterion"]


def test_scan_and_header() -> None:
    assert lean.scan("theorem sufficient : True := by sorry") == ["sorry"]
    assert (
        lean.scan("-- sorry in a comment\ntheorem x : True := trivial") == []
    )
    assert "set_option debug.skipKernelTC" in lean.scan(
        "set_option debug.skipKernelTC true in theorem x : True := trivial"
    )
    text = lean.header(
        "Backdoor", lean.Term.from_json(BACKDOOR_TERM), BACKDOOR
    )
    assert (
        "def F : Term (Fin 3) := { summed := {2}, factors := [(2, ∅), (1, {0, 2})] }"
        in text
    )


def test_body_prefers_workdir_file(tmp_path: Path) -> None:
    from experiments.discovery_loop.__main__ import BODY_FILE, _body

    call = {"call_id": "00001_prove"}
    answer = {"body": "short", "imports": [], "notes": ""}
    assert _body(tmp_path, call, answer) == "short"
    workdir = tmp_path / "00001_prove" / "workdir"
    workdir.mkdir(parents=True)
    (workdir / BODY_FILE).write_text("theorem necessary : True := trivial")
    assert _body(tmp_path, call, answer).startswith("theorem necessary")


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
    assert isinstance(term, lean.Term)
    assert "Formula" not in lean.header("X", term, {"op": "true"})
    assert "Formula" not in lean.footer("X", "necessary", term)


def _checked(
    name, term, crit, direction, body, directory, *, filename, **kwargs
):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / filename).write_text(
        lean.assemble(name, term, crit, direction, body, **kwargs)
    )
    return lean.CheckResult("proved")


def test_prove_prompt_states_the_nested_theorem(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    prompts: list[str] = []

    def ask(log: Path, context: Any, role: str, prompt: str) -> Any:
        prompts.append(prompt)
        return {"imports": [], "body": "x", "notes": ""}, {"call_id": "1"}

    monkeypatch.setattr(loop, "ask", ask)
    monkeypatch.setattr(lean, "check", _checked)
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
    assert str(lean.PROJECT / "IdTheory/Formula.lean") in prompt
    assert "def Sufficient {k : ℕ} (F : Formula (Fin (k + 2)))" in prompt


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


def test_joint_kernel_keeps_conditioning_and_binding():
    joint = {"type": "prob", "target": ["B", "A"], "given": ["T"]}
    scope = {"type": "sum", "over": ["A", "B"], "body": joint}
    assert lean.term_lean(lean.shape_from_json(scope)) == (
        "(.sum {2, 3} (.mul (.prob 2 {0}) (.prob 3 {0, 2})))"
    )


@pytest.mark.parametrize("sets", [False, True])
def test_proofs_to_library(tmp_path, monkeypatch, sets):
    # The fixed answers exercise the handoff, not the mathematical theorem.
    out = tmp_path / "shapes"
    out.mkdir()
    data = {
        "index": 0,
        "shape": "adjust for A",
        "term": BACKDOOR_TERM,
        "criterion": BACKDOOR,
        "rendered": "back-door",
        "status": "exact",
        "rounds": [],
        "answer": None,
        "falsification": {
            "false_positive": 0,
            "false_negative": 0,
            "unstable": 0,
        },
    }
    if sets:
        data.update(
            drops=[{"op": "false"}],
            rendered={"C": "back-door", "D": ["never"]},
        )
    path = out / ("exact_00.json" if sets else "conjecture_00.json")
    write_json(path, data)
    answer = {
        "imports": [],
        "body": "theorem exampleTest : True := trivial",
        "notes": "",
    }
    monkeypatch.setattr(loop, "ask", lambda *args: (answer, {"call_id": "1"}))
    monkeypatch.setattr(lean, "check", _checked)
    lib = tmp_path / "library"
    base = tmp_path / "base"
    base.mkdir()
    args = argparse.Namespace(
        conjecture=path,
        rounds=1,
        out=out,
        log=tmp_path / "log",
        resume=None,
        start_body=None,
        library=lib,
        base=base,
        command="augment-sets" if sets else "augment",
    )
    record = lib / "discovered_shape00.json"
    args.direction = "sufficient"
    loop.prove(args)
    loop.augment(args)
    assert not record.exists()
    if not sets:
        shape = {"shape": data["shape"], "term": data["term"]}
        assert loop._proved([out], 0, shape)
        assert not loop._proved([out], 0, {**shape, "shape": "other"})
        write_json(path, {**data, "status": "sufficient"})
        assert not loop._proved([out], 0, shape)
        write_json(path, data)
    args.direction = "necessary"
    loop.prove(args)
    write_json(path, {**data, "criterion": {"op": "true"}})
    loop.augment(args)
    assert not record.exists()
    assert not iteration(tmp_path)["shapes"]["0"]["proofs"]
    write_json(path, data)
    if not sets:
        selection = out / "selection.json"
        for stale in ([], [{**shape, "index": 0, "term": FRONTDOOR}]):
            write_json(selection, stale)
            loop.augment(args)
            assert not record.exists()
            assert not iteration(tmp_path)["shapes"]
        write_json(selection, [{**shape, "index": 0}])
    loop.augment(args)
    assert read_json(record)["sets"] == sets
    report = iteration(tmp_path)
    assert report["shapes"]["0"]["proofs"]["necessary"]["status"] == "proved"
    assert len(report["library"]) == 1
    if not sets:
        write_json(selection, [{**shape, "index": 0, "term": FRONTDOOR}])
        assert not iteration(tmp_path)["library"]
        write_json(selection, [{"index": 0, "shape": data["shape"]}])
        assert iteration(tmp_path)["library"] == report["library"]
    problem = Problem.parse("Z -> T; Z -> Y; T -> Y", "p(Y | do(T))")
    config = PipelineInput(
        problem, SearchMethod.COMPLETE, bound=0, library=str(lib)
    )
    results = run(config).distances["library_formulas"]
    assert any(record.stem in r["procedures"] for r in results)
    assert record.stem not in registered()

    (out / "proofs/Shape00_necessary_01.lean").write_text("-- replaced")
    assert "necessary" not in iteration(tmp_path)["shapes"]["0"]["proofs"]
    with pytest.raises(ValueError, match="fresh"):
        loop.augment(args)
