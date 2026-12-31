import csv
import json

import pytest
from hiprof import HPFalsifier

from experiments.established_papers import __main__ as runner
from experiments.established_papers.extract_shapes import extract_run
from experiments.established_papers.rescore import rescore
from formula_search.agentic import ChatGPT, Codex
from formula_search.agentic.best_first import __main__ as best_first
from formula_search.agentic.evaluation import RunResult
from formula_search.pipeline import Problem

CASES = {k: json.loads(p.read_text()) for k, p in runner.CASE_FILES.items()}


def test_rescore_two_saved_runs_on_one_graph(tmp_path):
    case = CASES["guo_2b"]
    problem = {key: case[key] for key in ("graph", "query")}
    paths = []
    for prompt in ("basic", "validity-domain"):
        path = tmp_path / prompt / "guo_2b.json"
        path.parent.mkdir()
        path.write_text(
            json.dumps(
                {
                    "config": {
                        "problem": problem,
                        "prompt": prompt,
                        "library": "old",
                    },
                    "verified_formulas": [
                        "sum_{M, Z} { p(Z) p(M | X) p(Y | M, X, Z) }"
                    ],
                }
            )
        )
        paths.append(path)
    out = tmp_path / "scored"
    rescore(paths, out, workers=1)
    with (out / "summary.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    assert len(rows) == 2
    for path, row in zip(paths, rows, strict=True):
        assert "distances" not in json.loads(path.read_text())
        saved = json.loads(
            (out / f"{path.parent.name}-{path.name}").read_text()
        )
        assert saved["config"]["library"] is None
        assert saved["distances"]["library_scope"] == "built_in_and_bundled"
        assert row["library_status"] == "ok"
        assert row["saved_library"] == ""
        assert row["built_in_library"] == "7"
        assert row["expanded_library"] == "20"
        assert row["built_in_outside_profiles"] == "1"
        assert row["expanded_outside_profiles"] == "0"


def test_rescore_keeps_id_scores_without_a_library_comparison(tmp_path):
    problem = {"graph": "X -> Y; Z <-> Y", "query": "p(Y | do(X), Z)"}
    path = tmp_path / "conditional.json"
    data = {
        "config": {"problem": problem},
        "verified_formulas": ["p(Y | X, Z)"],
        "mean_pairwise_distance": 0.9,
    }
    path.write_text(json.dumps(data))
    out = tmp_path / "scored"
    rescore([path], out, workers=1)
    saved = json.loads((out / f"{path.parent.name}-{path.name}").read_text())
    assert "mean_pairwise_distance" not in saved
    assert saved["distances"]["mean_pairwise_distance"] == 0
    with (out / "summary.csv").open() as stream:
        (row,) = csv.DictReader(stream)
    assert row["library_status"] == "unsupported_query"
    assert row["expanded_library"] == row["expanded_outside_profiles"] == ""
    assert float(row["mean_pairwise_distance_with_baseline"]) == 0


def test_rescore_rejects_output_name_collision(tmp_path):
    paths = [tmp_path / "a-b/c.json", tmp_path / "a/b-c.json"]
    with pytest.raises(ValueError, match="filenames"):
        rescore(paths, tmp_path / "scored", workers=1)


@pytest.mark.parametrize("name", CASES)
def test_reference_identifies_target(name):
    case = CASES[name]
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
    assert formulas[position - 1] == CASES["shpitser_1b"]["paper_formula"]
    assert runner.main(args) != folder


@pytest.mark.parametrize("path", sorted(runner.PARAMETERS.glob("*.json")))
def test_one_experiment_per_file(path, tmp_path, monkeypatch):
    monkeypatch.setattr(runner, "CASE_FILES", {})
    monkeypatch.setenv("CODEX_MODEL", "environment-default")
    standalone = tmp_path / path.name
    standalone.write_bytes(path.read_bytes())
    cases, configs = runner.parse_args(["--json", str(standalone)])
    assert list(cases) == list(configs) == [path.stem]
    case, config = cases[path.stem], configs[path.stem]
    assert config.problem == Problem.parse(case["graph"], case["query"])
    assert config.method == case["method"]
    case_id = path.stem.removesuffix(f"_{config.method}")
    assert case_id != path.stem
    for field in ("paper", "graph", "query", "paper_formula"):
        assert case[field] == CASES[case_id][field]
    if config.method in ("one_step", "best_first"):
        assert config.provider == case["provider"]
        assert config.model == case["model"]
        assert config.reasoning == case["reasoning"]
    if config.method == "one_step":
        assert config.prompt == case["prompt"]


@pytest.mark.parametrize("names", [["guo_1a"], ["guo_1a", "guo_2b"]])
def test_json_rejects_case_references(names, tmp_path, monkeypatch):
    monkeypatch.setattr(runner, "RESULTS", tmp_path / "runs")
    file = tmp_path / "run.json"
    file.write_text(json.dumps({"method": "enumeration", "cases": names}))
    with pytest.raises(SystemExit):
        runner.main(["--json", str(file)])
    assert not runner.RESULTS.exists()


@pytest.mark.parametrize("key", ["provider", "model", "reasoning", "prompt"])
def test_one_step_requires_explicit_settings(key, tmp_path):
    params = runner.json_case("guo_1a_one_step.json")["guo_1a_one_step"]
    del params[key]
    file = tmp_path / "run.json"
    file.write_text(json.dumps(params))
    with pytest.raises(SystemExit):
        runner.parse_args(["--json", str(file)])


def test_enumeration_cli_on_admg(tmp_path, monkeypatch):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)
    filename = "gorbach_1c_enumeration.json"
    folder = runner.main(["--json", filename])
    saved = json.loads((folder / filename).read_text())
    assert saved["config"]["method"] == "enumeration"
    assert len(saved["verified_formulas"]) == 2
    assert len(saved["distances"]["pairwise_distances"]) == 1
    assert saved["library_matches"] == [1, 2]
    assert saved["novel_classes"] == []
    assert extract_run(saved)["formulas"] == []
    with (folder / "summary.csv").open() as stream:
        (row,) = csv.DictReader(stream)
    assert row["provider"] == row["model"] == ""
    assert row["novel_classes"] == row["unchecked"] == "0"
    assert row["status"] == "ok"
    assert int(row["hiprof_reference_matches"]) >= 1


@pytest.mark.parametrize(
    "settings",
    [
        {"method": "one_step", "prompt": "validity-domain"},
        {"method": "best_first", "max_steps": 1, "seed": 7},
    ],
)
def test_json_configures_agent_run(tmp_path, monkeypatch, settings):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)
    monkeypatch.setenv("CODEX_MODEL", "environment-default")
    case = {
        "graph": "X -> Y",
        "query": "p(Y | do(X))",
        "provider": "codex",
        "model": "chosen-model",
        "reasoning": "high",
        **settings,
    }
    file = tmp_path / "toy.json"
    file.write_text(json.dumps(case))
    calls = []

    def complete(self, prompt, **kwargs):
        calls.append((self.model, self.reasoning_effort))
        if settings["method"] == "one_step":
            assert "validity domain" in prompt
            return "[]"
        assert json.loads(prompt)["moves_remaining"] == 1
        return '{"move": 1}'

    monkeypatch.setattr(Codex, "complete", complete)
    folder = runner.main(["--json", str(file)])
    assert calls == [("chosen-model", "high")]
    saved = json.loads((folder / "toy.json").read_text())
    for key in (*settings, "model", "provider", "reasoning"):
        assert saved["config"][key] == case[key]
    with (folder / "summary.csv").open() as stream:
        assert next(csv.DictReader(stream))["model"] == case["model"]


@pytest.mark.parametrize(
    "settings",
    [
        {},
        {"method": "unknown"},
        {"method": "one_step", "reasoning": "typo"},
        {"method": "one_step", "prompt": "typo"},
        {"method": "best_first"},
        {"method": "best_first", "max_steps": False},
        {"method": "enumeration", "provider": "codex"},
        {"method": "astar", "bound": -1},
    ],
)
def test_invalid_json_options_fail_before_run(tmp_path, monkeypatch, settings):
    monkeypatch.setattr(runner, "RESULTS", tmp_path / "runs")
    file = tmp_path / "toy.json"
    case = {"graph": "X -> Y", "query": "p(Y | do(X))", **settings}
    file.write_text(json.dumps(case))
    with pytest.raises(SystemExit):
        runner.main(["--json", str(file)])
    assert not runner.RESULTS.exists()


def test_agent_selection_and_duplicate_matches(tmp_path, monkeypatch):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)

    def fake_search(graph, query, max_steps, *, model, option_seed):
        assert isinstance(model, Codex)
        assert model.reasoning_effort == "high"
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

    monkeypatch.setenv("CODEX_MODEL", "test-codex")
    monkeypatch.setattr(Codex, "complete", complete)
    folder = runner.main(
        ["one_step", "--prompt", "validity-domain", "--case", "tikka_1"]
    )
    (prompt,) = seen
    assert "validity domain" in prompt
    assert CASES["tikka_1"]["paper_formula"] not in prompt
    case = json.loads((folder / "cases.json").read_text())["tikka_1"]
    assert case["variables_by_dataset"] == {
        "employee_survey": ["A", "B", "X"],
        "employee_registry": ["B", "E", "X", "Y"],
    }
    saved = json.loads((folder / "tikka_1.json").read_text())
    assert saved["config"]["provider"] == "codex"
    with (folder / "summary.csv").open() as stream:
        row = next(csv.DictReader(stream))
        assert (row["provider"], row["model"]) == ("codex", "test-codex")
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
    ("effort", "timeout"), [("medium", 300), ("xhigh", 600)]
)
def test_json_filename_and_reasoning(tmp_path, monkeypatch, effort, timeout):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)
    monkeypatch.setenv("OPENAI_API_KEY", "offline-test")
    monkeypatch.chdir(tmp_path)

    def request(self, payload):
        assert payload["reasoning_effort"] == effort
        assert self.timeout == timeout
        assert self.max_retries == 0
        return "[]"

    monkeypatch.setattr(ChatGPT, "_request", request)
    case = dict(
        CASES["guo_2b"],
        method="one_step",
        provider="chatgpt",
        model="test-model",
        reasoning=effort,
        prompt="basic",
    )
    (tmp_path / "guo_2b.json").write_text(json.dumps(case))
    folder = runner.main(["--json", "guo_2b.json"])
    saved = json.loads((folder / "guo_2b.json").read_text())
    assert saved["config"]["reasoning"] == effort
    assert saved["config"]["problem"]["query"] == "p(Y | do(X))"
    assert json.loads((folder / "cases.json").read_text()) == {"guo_2b": case}


@pytest.mark.parametrize("method", ["astar", "derivation"])
def test_json_symbolic_budget_is_fixed(method, tmp_path, monkeypatch):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)
    file = tmp_path / "toy.json"
    case = {
        "method": method,
        "graph": "X -> Y",
        "query": "p(Y | do(X))",
        "bound": 1,
    }
    file.write_text(json.dumps(case))
    folder = runner.main(["--json", str(file)])
    saved = json.loads((folder / "toy.json").read_text())
    assert saved["config"]["method"] == method
    assert saved["config"]["bound"] == 1
    assert "p(Y | X)" in saved["verified_formulas"]
    with pytest.raises(SystemExit):
        runner.parse_args(["--json", str(file), "--bound", "0"])
    assert json.loads(file.read_text()) == case


def test_custom_json_without_paper_formula(tmp_path, monkeypatch):
    monkeypatch.setattr(runner, "RESULTS", tmp_path)
    file = tmp_path / "toy.json"
    case = {"graph": "X -> Y", "query": "p(Y | do(X))"}
    file.write_text(json.dumps(dict(case, method="astar", bound=0)))
    folder = runner.main(["--json", str(file)])
    saved = json.loads((folder / "toy.json").read_text())
    assert saved["config"]["problem"] == case
    assert "p(Y | X)" in saved["verified_formulas"]
    with (folder / "summary.csv").open() as f:
        (row,) = csv.DictReader(f)
    assert row["hiprof_reference_matches"] == row["matching_positions"] == ""


def test_json_and_case_are_mutually_exclusive():
    with pytest.raises(SystemExit):
        runner.parse_args(
            ["--json", "guo_1a_one_step.json", "--case", "tikka_1"]
        )
