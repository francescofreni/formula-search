import csv
import json

import pytest
from hiprof import HPFalsifier

from experiments.established_papers import __main__ as runner
from formula_search.agentic.best_first import __main__ as best_first
from formula_search.agentic.evaluation import RunResult
from formula_search.pipeline import Problem


@pytest.mark.parametrize("name", runner.CASES)
def test_reference_identifies_target(name):
    case = runner.CASES[name]
    problem = Problem.parse(case["graph"], case["query"])
    expected = "ADMG" if problem.graph.bidirected else "DAG"
    assert case["graph_type"] == expected
    assert HPFalsifier(str(problem.graph)).check(
        str(problem.query), case["paper_formula"]
    )


@pytest.mark.parametrize("method", ["derivation", "astar"])
def test_symbolic_run_preserves_outputs_and_compares_off_graph(
    method, tmp_path, monkeypatch
):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)
    args = [method, "--bound", "0", "--case", "shpitser_1b"]
    folder = runner.main(args)
    saved = json.loads((folder / "shpitser_1b.json").read_text())
    formulas = saved["verified_formulas"]
    assert "p(Y | X)" in formulas
    assert saved["derivations"]
    with (folder / "summary.csv").open() as f:
        (row,) = csv.DictReader(f)
    assert row["status"] == "ok"
    assert saved["distances"]["mean_pairwise_distance"] == 0.5
    for key in runner.DISTANCE_COLUMNS:
        assert float(row[key]) == saved["distances"][key]
    # Both identify the target here. Only the adjustment matches off graph.
    assert row["hiprof_reference_matches"] == "1"
    (position,) = json.loads(row["matching_positions"])
    assert (
        formulas[position - 1] == runner.CASES["shpitser_1b"]["paper_formula"]
    )
    assert runner.main(args) != folder


def test_agent_selection_and_duplicate_matches(tmp_path, monkeypatch):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)

    def fake_search(graph, query, max_steps, *, model, option_seed, reasoning):
        assert reasoning == "high"
        assert max_steps == 3 and option_seed == 11
        formulas = ["sum_{Z} { p(Y | X, Z) p(Z) }"] * 2
        return RunResult(verified_formulas=formulas)

    monkeypatch.setattr(best_first, "run", fake_search)
    folder = runner.main(
        [
            "best_first",
            "--reasoning",
            "high",
            "--max-steps",
            "3",
            "--seed",
            "11",
            "--case",
            "wu_3a",
            "--case",
            "shpitser_1a",
            "gorbach_1c",
        ]
    )
    with (folder / "summary.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert [r["status"] for r in rows] == [
        "skipped_admg",
        "ok",
        "skipped_admg",
    ]
    assert rows[0]["mean_pairwise_distance"] == ""
    assert float(rows[1]["mean_pairwise_distance"]) == 0.0
    assert json.loads(rows[1]["matching_positions"]) == [1, 2]
    assert not (folder / "wu_3a.json").exists()


def test_one_step_forwards_prompt_without_reference(tmp_path, monkeypatch):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)
    seen = []

    def complete(self, prompt):
        seen.append(prompt)
        return "[]"

    monkeypatch.setenv("OPENAI_API_KEY", "offline-test")
    monkeypatch.setattr(runner.ChatGPT, "complete", complete)
    folder = runner.main(
        ["one_step", "--prompt", "validity-domain", "--case", "tikka_1"]
    )
    (prompt,) = seen
    assert "validity domain" in prompt
    assert runner.CASES["tikka_1"]["paper_formula"] not in prompt
    case = json.loads((folder / "cases.json").read_text())["tikka_1"]
    assert case["variables_by_dataset"] == {
        "employee_survey": ["A", "B", "X"],
        "employee_registry": ["B", "E", "X", "Y"],
    }
    saved = json.loads((folder / "tikka_1.json").read_text())
    assert saved["verified_formulas"] == []
    assert saved["distances"]["pairwise_distances"] == []
    assert saved["distances"]["mean_pairwise_distance_with_library"] is None


@pytest.mark.parametrize(
    "args", [["best_first", "--max-steps", "0"], ["astar", "--bound", "-1"]]
)
def test_invalid_budget_creates_no_run(args, tmp_path, monkeypatch):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)
    with pytest.raises(SystemExit):
        runner.main([*args, "--case", "wu_3a"])
    assert not list(tmp_path.iterdir())


@pytest.mark.parametrize(
    ("flags", "expected", "timeout"),
    [([], "medium", 300), (["--reasoning", "xhigh"], "xhigh", 600)],
)
def test_json_filename_and_reasoning(
    tmp_path, monkeypatch, flags, expected, timeout
):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)
    monkeypatch.setenv("OPENAI_API_KEY", "offline-test")
    monkeypatch.chdir(tmp_path)

    def request(self, payload):
        assert payload["reasoning_effort"] == expected
        assert self.timeout == timeout
        assert self.max_retries == 0
        return "[]"

    monkeypatch.setattr(runner.ChatGPT, "_request", request)
    folder = runner.main(["one_step", "--json", "guo_1a.json", *flags])
    saved = json.loads((folder / "guo_1a.json").read_text())
    assert saved["config"]["reasoning"] == expected
    assert saved["config"]["problem"]["query"] == "p(Y | do(A))"
    assert json.loads((folder / "cases.json").read_text()) == {
        "guo_1a": runner.CASES["guo_1a"]
    }


def test_custom_json_without_paper_formula(tmp_path, monkeypatch):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)
    file = tmp_path / "toy.json"
    case = {"graph": "X -> Y", "query": "p(Y | do(X))"}
    file.write_text(json.dumps(case))
    folder = runner.main(["astar", "--json", str(file), "--bound", "0"])
    saved = json.loads((folder / "toy.json").read_text())
    assert saved["config"]["problem"] == case
    assert "p(Y | X)" in saved["verified_formulas"]
    with (folder / "summary.csv").open() as f:
        (row,) = csv.DictReader(f)
    assert row["hiprof_reference_matches"] == row["matching_positions"] == ""


def test_json_and_case_are_mutually_exclusive():
    with pytest.raises(SystemExit):
        runner.parse_args(
            ["one_step", "--json", "guo_1a.json", "--case", "tikka_1"]
        )
