import json
from unittest.mock import ANY, Mock, patch

import pytest

from formula_search import pipeline
from formula_search.agentic import ChatGPT
from formula_search.docalculus import Query
from formula_search.evaluator import Task
from formula_search.graph import ADMG
from formula_search.pipeline import (
    PipelineInput,
    PipelineOutput,
    Problem,
    SearchMethod,
    run,
)


def test_task_and_typed_inputs_share_the_same_problem():
    task = Task("X -> Y", "X", "Y")
    problem = task.problem
    assert problem == Problem.parse(task.graph, task.target)
    parsed = Problem.parse(problem.graph, problem.query)
    assert parsed.graph is problem.graph
    assert parsed.query is problem.query


def test_typed_graph_cannot_bypass_cycle_check():
    graph = ADMG(frozenset("XY"), frozenset({("X", "Y"), ("Y", "X")}))
    with pytest.raises(ValueError, match="directed cycle"):
        Problem.parse(graph, "p(Y | do(X))")


def test_typed_query_is_validated_against_graph():
    with pytest.raises(ValueError, match="not nodes"):
        Problem(ADMG.parse("X -> Y"), Query(frozenset("Y"), frozenset("Z")))


@pytest.mark.parametrize("method", [SearchMethod.COMPLETE, SearchMethod.ASTAR])
def test_symbolic_search_preserves_conditional_target_on_admg(method):
    problem = Problem.parse("X -> Y; Z <-> Y", "p(Y | do(X), Z)")
    config = PipelineInput(problem, method, bound=0)
    result = run(config)
    assert isinstance(result, PipelineOutput)
    assert result.config == config
    assert result.derivations and not result.proposals
    assert result.verified_formulas == [p.formula for p in result.derivations]
    for proof in result.derivations:
        assert proof.query == problem.query and proof.verify(problem.graph)

    data = json.loads(result.to_json(indent=2))
    assert data == result.to_dict()
    assert data["config"]["problem"] == {
        "graph": str(problem.graph),
        "query": str(problem.query),
    }
    assert data["config"]["method"] == method.value
    assert type(result.to_dict()["config"]["method"]) is str
    assert data["config"]["bound"] == 0
    assert data["derivations"][0]["query"] == str(problem.query)
    assert data["distances"] == result.distances
    assert result.distances["library_status"] == "unsupported_query"
    assert result.distances["baseline_formula"] == "p(Y | X, Z)"
    assert result.distances["mean_pairwise_distance_with_library"] is None


@pytest.mark.parametrize("method", [SearchMethod.COMPLETE, SearchMethod.ASTAR])
def test_admg_scores_formulas_against_id_and_the_library(method):
    problem = Problem.parse("X -> Y; Z -> Y; Y <-> Z", "p(Y | do(X))")
    scores = run(PipelineInput(problem, method, bound=2)).distances
    assert scores["mean_pairwise_distance"] == 0.5
    assert scores["mean_pairwise_distance_with_baseline"] == pytest.approx(
        1 / 3
    )
    assert scores["library_status"] == "ok"
    assert len(scores["library_formulas"]) == 4
    assert len(scores["library_distances"]) == 2
    assert scores["mean_pairwise_distance_with_library"] == pytest.approx(0.3)


def test_enumeration_on_four_node_dag():
    problem = Problem.parse("Z -> X; X -> M; M -> Y; Z -> Y", "p(Y | do(X))")
    with patch.object(pipeline, "create_search_model") as create:
        result = run(PipelineInput(problem, SearchMethod.ENUMERATION))
    create.assert_not_called()
    formulas = result.verified_formulas
    assert len(formulas) == 55
    assert len(result.distances["library_formulas"]) == 7
    assert len(result.novelty.novel_classes) == 13
    assert len(result.novelty.library_matches) == 32
    assert not result.novelty.unchecked_formulas
    assert sum("X'" in f for f in formulas) == 30
    assert sum("icd_" in f for f in formulas) == 19
    assert "sum_{Z} { p(Y | X, Z) p(Z) }" in formulas
    # The copied treatment must remain distinct from the fixed X.
    assert (
        "sum_{M, X', Z} { p(M | X, Z) p(X') p(Y | M, X') p(Z | X') }"
        in formulas
    )
    assert len(result.distances["library_distances"]) == len(formulas)
    assert not result.derivations and not result.proposals


def test_enumeration_preserves_hidden_confounding():
    problem = Problem.parse("X -> Y; X <-> Y", "p(Y | do(X))")
    result = run(PipelineInput(problem, SearchMethod.ENUMERATION))
    assert result.verified_formulas == []


def test_enumeration_rejects_conditional_queries_and_proof_bounds():
    problem = Problem.parse("X -> Y; Z -> Y", "p(Y | do(X), Z)")
    with pytest.raises(ValueError, match="no conditions"):
        run(PipelineInput(problem, SearchMethod.ENUMERATION))
    with pytest.raises(ValueError, match="proof-cost"):
        run(PipelineInput(problem, SearchMethod.ENUMERATION, bound=2))


def test_unique_order_still_scores_missing_edges():
    problem = Problem.parse("X -> Z; Z -> Y", "p(Y | do(X))")
    formulas = ["p(Y | X)", "sum_{Z} { p(Z | X) p(Y | Z) }"]
    with patch("distance_metric.estimator.sample_topological_order") as sample:
        scores = pipeline.check_distances(
            problem.graph, problem.query, formulas
        )
    sample.assert_not_called()
    assert scores["mean_pairwise_distance"] == 0.5


def test_unidentifiable_admg_returns_empty_search_without_id_baseline():
    problem = Problem.parse("X -> Y; X <-> Y", "p(Y | do(X))")
    result = run(PipelineInput(problem, SearchMethod.COMPLETE, bound=0))
    assert result.verified_formulas == []
    assert result.distances["library_status"] == "no_formulas"
    assert result.distances["baseline_formula"] is None
    assert result.distances["farthest_from_baseline"] is None
    assert result.distances["mean_pairwise_distance_with_baseline"] is None


@pytest.mark.parametrize(
    "method", [SearchMethod.ONE_STEP, SearchMethod.BEST_FIRST]
)
def test_agents_reject_hidden_confounding_before_calling_model(method):
    problem = Problem.parse("X -> M; M -> Y; X <-> Y", "p(Y | do(X))")
    with patch.object(pipeline, "create_search_model") as create:
        with pytest.raises(ValueError, match="fully observed DAG"):
            run(PipelineInput(problem, method, provider="chatgpt"))
        create.assert_not_called()

    model = Mock()
    with pytest.raises(ValueError, match="fully observed DAG"):
        run(PipelineInput(problem, method), model=model)
    model.complete.assert_not_called()


def test_best_first_never_mistakes_a_cost_bound_for_a_move_budget():
    problem = Problem.parse("X -> Y", "p(Y | do(X))")
    model = Mock()
    with pytest.raises(ValueError, match="max_steps"):
        run(
            PipelineInput(problem, SearchMethod.BEST_FIRST, bound=1),
            model=model,
        )
    model.complete.assert_not_called()


def test_reuse_problem_across_agents():
    problem = Problem.parse("X -> Y", "p(Y | do(X))")
    model = Mock()
    valid = {"formula": "p(Y | X)"}
    model.complete.return_value = json.dumps(
        [valid, {"formula": "p(Y)"}, {"formula": 7}, valid]
    )
    one = PipelineInput(
        problem, SearchMethod.ONE_STEP, prompt="validity-domain"
    )
    with patch.object(
        pipeline, "check_distances", wraps=pipeline.check_distances
    ) as score:
        result = run(one, model=model)
        data = json.loads(result.to_json())
    score.assert_called_once_with(
        problem.graph,
        problem.query,
        ["p(Y | X)", "p(Y | X)"],
        library=ANY,
        library_dir=None,
    )
    assert data["distances"] == result.distances
    assert len(result.distances["pairwise_distances"]) == 1
    assert len(result.distances["library_distances"]) == 2
    assert isinstance(result, PipelineOutput)
    assert result.verified_formulas == ["p(Y | X)", "p(Y | X)"]
    assert not result.derivations
    assert data == result.to_dict()
    assert data["verified_formulas"] == result.verified_formulas
    assert [p["status"] for p in data["proposals"]] == [
        "accepted",
        "falsified",
        "malformed",
        "accepted",
    ]
    assert "validity domain" in model.complete.call_args.args[0]

    model.reset_mock()
    model.complete.return_value = '{"move": 1}'
    best = PipelineInput(problem, SearchMethod.BEST_FIRST, max_steps=1)
    empty = run(best, model=model)
    assert isinstance(empty, PipelineOutput)
    assert not empty.verified_formulas and not empty.proposals
    assert json.loads(empty.to_json())["config"]["max_steps"] == 1
    model.complete.assert_called_once()
    assert json.loads(model.complete.call_args.args[0])["moves_remaining"] == 1


def test_best_first_serializes_a_completed_submission():
    problem = Problem.parse("X -> Y", "p(Y | do(X))")
    config = PipelineInput(problem, SearchMethod.BEST_FIRST, max_steps=2)

    def choose(prompt, **kwargs):
        options = json.loads(prompt)["options"]
        move = next(o for o in options if o["rule"] in ("base", "submit"))
        return json.dumps({"move": move["id"]})

    model = Mock()
    model.complete.side_effect = choose
    result = run(config, model=model)
    data = json.loads(result.to_json())
    assert data == result.to_dict()
    assert data["verified_formulas"] == ["p(Y | X)"]
    assert data["distances"]["baseline_formula"] == "p(Y | X)"
    assert data["distances"]["library_status"] == "ok"
    (proposal,) = data["proposals"]
    assert proposal["status"] == "accepted"
    assert proposal["formula"] in proposal["derivation"]


@pytest.mark.parametrize("method", ["one_step", "best_first"])
def test_agent_cli_json_and_reasoning(method, tmp_path, monkeypatch, capsys):
    import sys
    from importlib import import_module

    file = tmp_path / "toy.json"
    settings = (
        {"prompt": "basic"} if method == "one_step" else {"max_steps": 1}
    )
    experiment = {
        "graph": "X -> Y",
        "query": "p(Y | do(X))",
        "method": method,
        "provider": "chatgpt",
        "model": "test-model",
        "reasoning": "high",
        **settings,
    }
    file.write_text(json.dumps(experiment))
    monkeypatch.setattr(sys, "argv", [method, "--json", str(file)])
    monkeypatch.setenv("OPENAI_API_KEY", "offline-test")
    monkeypatch.setenv("XDG_CACHE_HOME", str(tmp_path))

    def request(self, payload):
        assert payload["reasoning_effort"] == "high"
        if method == "one_step":
            assert "DAG: X -> Y" in payload["messages"][0]["content"]
            return "[]"
        assert self.pacer is not None
        return '{"move": 1}'

    cli = import_module(f"formula_search.agentic.{method}.__main__")
    monkeypatch.setattr(ChatGPT, "_request", request)
    cli.main()
    assert json.loads(capsys.readouterr().out)["verified_formulas"] == []


def test_nonsequential_library_keeps_id_scores():
    problem = Problem.parse(
        "A -> B; A -> Y; B -> Y; X -> B; A <-> Y", "p(Y | do(X))"
    )
    scores = pipeline.check_distances(
        problem.graph, problem.query, ["p(Y | X)"]
    )
    assert scores["library_status"] == "unsupported_formula"
    assert scores["mean_pairwise_distance_with_library"] is None
    assert scores["baseline_distances"]
