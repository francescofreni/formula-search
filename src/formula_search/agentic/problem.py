"""Parse graph and query inputs for agentic formula search."""

from hiprof.formula import parse_and_validate
from hiprof.formula.formula import BaseKernel

from ..baselines.id import parse_query
from ..docalculus import Query
from ..graph import ADMG


def parse_problem(graph: str | ADMG, query: str | Query) -> tuple[ADMG, Query]:
    """Return a fully observed DAG and a validated interventional query.

    Accept HiProF text or the graph and query objects used by the search code.

    >>> graph, query = parse_problem("Z -> X; Z -> Y; X -> Y", "p(Y | do(X))")
    >>> str(query)
    'p(Y | do(X))'
    """
    dag = ADMG.parse_dag(str(graph))
    kernel = parse_and_validate(str(query)).formula
    if not isinstance(kernel, BaseKernel) or not kernel.treatments:
        raise ValueError(
            "Expected an interventional query such as p(Y | do(X))."
        )
    x, y, w = parse_query(
        dag,
        map(str, kernel.treatments),
        map(str, kernel.outputs),
        (str(v) for v in kernel.inputs if v not in kernel.treatments),
    )
    return dag, Query(outcomes=y, treatments=x, conditions=w)
