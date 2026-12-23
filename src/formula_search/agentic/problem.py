"""DAG-only input helper for existing agent callers."""

from ..docalculus import Query
from ..graph import ADMG
from ..problem import Problem


def parse_problem(graph: str | ADMG, query: str | Query) -> tuple[ADMG, Query]:
    """Return a fully observed DAG and a validated interventional query."""
    problem = Problem.parse(graph, query)
    problem.graph.require_dag()
    return problem.graph, problem.query
