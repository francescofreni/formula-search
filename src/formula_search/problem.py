"""Shared inputs for causal formula search."""

from __future__ import annotations

from dataclasses import KW_ONLY, dataclass
from enum import StrEnum

from hiprof.formula import parse_and_validate
from hiprof.formula.formula import BaseKernel

from .baselines.id import parse_query
from .docalculus import Query
from .graph import ADMG


class SearchMethod(StrEnum):
    """Search methods accepted by the formula pipeline."""

    ENUMERATION = "enumeration"
    COMPLETE = "derivation"
    ASTAR = "astar"
    ONE_STEP = "one_step"
    BEST_FIRST = "best_first"


@dataclass(frozen=True)
class Problem:
    """A DAG or ADMG and an interventional query on its observed variables."""

    graph: ADMG
    query: Query

    def __post_init__(self) -> None:
        graph = self.graph
        if any(
            len(edge) != 2 or not graph.nodes.issuperset(edge)
            for edge in (*graph.directed, *graph.bidirected)
        ):
            raise ValueError("Each edge must connect two graph nodes.")
        graph.topological_order()
        q = self.query
        if not q.treatments:
            raise ValueError("Expected an interventional query.")
        parse_query(graph, q.treatments, q.outcomes, q.conditions)

    @classmethod
    def parse(cls, graph: str | ADMG, query: str | Query) -> Problem:
        """Accept HiProF syntax or reuse already parsed objects."""
        if isinstance(graph, str):
            graph = ADMG.parse(graph)
        if isinstance(query, str):
            kernel = parse_and_validate(query).formula
            if isinstance(kernel, BaseKernel):
                treatments = frozenset(map(str, kernel.treatments))
                query = Query(
                    outcomes=frozenset(map(str, kernel.outputs)),
                    treatments=treatments,
                    conditions=frozenset(map(str, kernel.inputs)) - treatments,
                )
            else:
                raise ValueError("Expected a query such as p(Y | do(X)).")
        return cls(graph, query)


@dataclass(frozen=True)
class PipelineInput:
    """One search on a reusable problem. The seed controls option order."""

    problem: Problem
    method: SearchMethod
    _: KW_ONLY
    seed: int | None = 0
    prompt: str = "basic"
    provider: str | None = None
    model: str | None = None
    reasoning: str | None = None
    max_steps: int = 20
    bound: int | None = None
    library: str | None = None
