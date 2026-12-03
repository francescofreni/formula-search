import pytest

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
    informed = render_prompt(str(graph), str(query), variant="validity-domain")
    task = f"\n\nDAG: {graph}\nInterventional query: {query}"
    assert plain.endswith(task) and informed.endswith(task)
    assert informed.startswith(plain.removesuffix(task) + "\n\n")
    assert "validity domain" not in plain
    assert "3/5 = 0.6" in informed


def test_unknown_prompt_version_is_rejected() -> None:
    with pytest.raises(ValueError, match="Unknown one-step prompt"):
        render_prompt("X -> Y", "p(Y | do(X))", variant="typo")
