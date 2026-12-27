import json
import sys

import pytest

from formula_search.agentic.evaluation import RunResult, check_distances
from formula_search.agentic.one_step import __main__ as one_step
from formula_search.agentic.one_step import parse_problem
from formula_search.agentic.one_step.prompts import render_prompt
from formula_search.docalculus import Query
from formula_search.evaluator import Task
from formula_search.graph import ADMG


def test_existing_task_and_graph_objects() -> None:
    task = Task("Z -> X; Z -> Y; X -> Y", "X", "Y")
    dag = ADMG.parse_dag(task.graph)
    assert parse_problem(dag, task.query) == (dag, task.query)
    assert parse_problem(task.graph, task.target) == (dag, task.query)


def test_joint_conditional_query() -> None:
    dag, query = parse_problem(
        "X -> Y; T -> M; Z",
        "p(Y, M | Z, do(T, X))",
    )
    assert "Z" in dag.nodes
    assert query == Query(
        frozenset({"Y", "M"}), frozenset({"T", "X"}), frozenset({"Z"})
    )


@pytest.mark.parametrize(
    ("graph", "query"),
    [
        ("X -> Y; X <-> Y", "p(Y | do(X))"),
        ("X -> Y; Y -> X", "p(Y | do(X))"),
        ("X -> Y", "p(Y | do(A))"),
        ("X -> Y", "p(Y | do(X), Y)"),
        ("X -> Y", "p(Y | X)"),
        ("X -> Y; Z", "p(Y | do(X)) p(Z)"),
        ("X -> Y", "p(Y | do(X)"),
    ],
)
def test_invalid_problems(graph: str, query: str) -> None:
    with pytest.raises(ValueError):
        parse_problem(graph, query)


def test_prompt_versions_differ_only_in_the_metric_instructions() -> None:
    graph, query = parse_problem("Z -> X; X -> Y", "p(Y | do(X), Z)")
    plain = render_prompt(graph, query)
    informed = render_prompt(graph, query, variant="validity-domain")
    task = f"\n\nDAG: {graph}\nInterventional query: {query}"
    assert plain.endswith(task) and informed.endswith(task)
    assert informed.startswith(plain.removesuffix(task) + "\n\n")
    assert "validity domain" not in plain
    assert "3/5 = 0.6" in informed


def test_count_only_keeps_the_task_and_omits_distance_guidance() -> None:
    graph, query = parse_problem("Z -> X; X -> Y", "p(Y | do(X))")
    task = f"\n\nDAG: {graph}\nInterventional query: {query}"
    basic = render_prompt(graph, query, variant="basic")
    prompt = render_prompt(graph, query, variant="count-only")

    assert prompt.startswith(basic.removesuffix(task) + "\n\n")
    assert prompt.endswith(task)
    assert "number of distinct valid formulas" in prompt
    for term in ("validity domain", "distance", "novelty", "library"):
        assert term not in prompt.lower()


def test_guided_and_library_prompts_build_on_the_original() -> None:
    graph, query = parse_problem("Z -> X; X -> Y", "p(Y | do(X))")
    task = f"\n\nDAG: {graph}\nInterventional query: {query}"
    original = render_prompt(graph, query, variant="validity-domain")
    guided = render_prompt(graph, query, variant="validity-domain-guided")
    library = render_prompt(graph, query, variant="validity-domain-library")

    assert guided.startswith(original.removesuffix(task) + "\n\n")
    assert library.startswith(guided.removesuffix(task) + "\n\n")
    assert guided.endswith(task) and library.endswith(task)
    assert "average distance" in guided and "library" not in guided
    assert "library novelty" in library


def test_unknown_prompt_version_is_rejected() -> None:
    graph, query = parse_problem("X -> Y", "p(Y | do(X))")
    with pytest.raises(ValueError, match="Unknown one-step prompt"):
        render_prompt(graph, query, variant="typo")


def test_run_returns_shared_result_with_all_verdicts(monkeypatch):
    graph, query = parse_problem("X -> Y", "p(Y | do(X))")
    valid = {"formula": "p(Y | X)", "derivation": "test"}
    reply = json.dumps([valid, {"formula": 7}, {"formula": "p(Y)"}, valid])
    monkeypatch.setenv("OPENAI_API_KEY", "offline-test")
    monkeypatch.setattr(
        one_step.ChatGPT, "complete", lambda self, prompt: reply
    )
    result = one_step.run(graph, query, "basic")
    assert isinstance(result, RunResult)
    assert [p["status"] for p in result.proposals] == [
        "accepted",
        "malformed",
        "falsified",
        "accepted",
    ]
    assert result.proposals[1]["formula"] == 7
    assert "reason" in result.proposals[1]
    assert result.verified_formulas == [valid["formula"], valid["formula"]]


def test_cli_compares_only_accepted_formulas(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    graph = "X -> Y; Z -> Y"
    target = "p(Y | do(X))"
    crude = "p(Y | X)"
    adjusted = "sum_{Z} { p(Z) p(Y | X, Z) }"
    reply = json.dumps([{"formula": f} for f in [crude, "p(Y)", adjusted]])
    monkeypatch.setenv("OPENAI_API_KEY", "offline-test")
    monkeypatch.setattr(
        one_step.ChatGPT, "complete", lambda self, prompt: reply
    )
    monkeypatch.setattr(
        sys, "argv", ["one_step", "--graph", graph, "--query", target]
    )
    one_step.main()
    report = json.loads(capsys.readouterr().out)

    assert [p["status"] for p in report["proposals"]] == [
        "accepted",
        "falsified",
        "accepted",
    ]
    assert report["config"]["problem"]["query"] == "p(Y | do(X))"
    assert report["config"]["problem"]["graph"]
    assert report["verified_formulas"] == [crude, adjusted]
    assert report["library_status"] == "ok"
    assert len(report["library_formulas"]) == 4
    assert [r["formula"] for r in report["library_distances"]] == [
        crude,
        adjusted,
    ]
    assert report["mean_pairwise_distance_with_library"] == pytest.approx(0.3)
    assert report["baseline_formula"] == adjusted
    # Either direction of the missing X-Z arrow invalidates exactly one formula.
    assert report["pairwise_distances"] == [
        {"formula_a": crude, "formula_b": adjusted, "distance": 0.5}
    ]
    assert report["mean_pairwise_distance"] == 0.5
    assert report["mean_pairwise_distance_with_baseline"] == pytest.approx(
        1 / 3
    )
    assert report["baseline_distances"] == [
        {"formula": crude, "distance": 0.5},
        {"formula": adjusted, "distance": 0.0},
    ]
    assert report["farthest_from_baseline"] == {
        "formula": crude,
        "distance": 0.5,
    }


@pytest.mark.parametrize("count", [0, 1, 2])
def test_distances_to_conditional_baseline(count: int) -> None:
    baseline = "p(Y | X, Z)"
    graph, query = parse_problem("X -> Y; Z -> Y", "p(Y | do(X), Z)")
    report = check_distances(graph, query, [baseline] * count)
    assert report["library_status"] == "unsupported_query"
    assert report["library_formulas"] == report["library_distances"] == []
    assert report["mean_pairwise_distance_with_library"] is None
    assert report["baseline_formula"] == baseline
    assert report["mean_pairwise_distance"] == 0.0
    assert report["mean_pairwise_distance_with_baseline"] == 0.0
    assert report["farthest_from_baseline"] == (
        {"formula": baseline, "distance": 0.0} if count else None
    )
    assert (
        report["baseline_distances"]
        == [{"formula": baseline, "distance": 0.0}] * count
    )
    assert report["pairwise_distances"] == [
        {"formula_a": baseline, "formula_b": baseline, "distance": 0.0}
    ] * (count * (count - 1) // 2)


def test_mean_pairwise_counts_repeated_proposals() -> None:
    graph, query = parse_problem("W -> Y; X -> Y; Z -> Y", "p(Y | do(X))")
    crude = "p(Y | X)"
    adjusted = "sum_{Z} { p(Z) p(Y | X, Z) }"
    report = check_distances(graph, query, [crude, adjusted, crude])

    assert report["baseline_formula"] not in {crude, adjusted}
    proposal_pair = report["pairwise_distances"][0]["distance"]
    crude_to_id, adjusted_to_id, _ = report["baseline_distances"]
    proposal_sum = 2 * proposal_pair
    baseline_sum = 2 * crude_to_id["distance"] + adjusted_to_id["distance"]
    assert report["mean_pairwise_distance"] == pytest.approx(proposal_sum / 3)
    assert report["mean_pairwise_distance_with_baseline"] == pytest.approx(
        (proposal_sum + baseline_sum) / 6
    )
