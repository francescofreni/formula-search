"""Project the premises of a derivation into discovery's criterion language."""

from collections.abc import Iterator
from itertools import pairwise
from typing import Any

from discovery.loop import criterion_lang as crit
from formula_search.docalculus import Query
from formula_search.lean.ir import Prob, base
from formula_search.lean.search import (
    Average,
    Chain,
    Conditional,
    Marginal,
    Nested,
    Proof,
    Pulled,
    Simplified,
)
from formula_search.lean.simplify import Rewrite
from formula_search.problem import Problem

from .archive import expanded

Criterion = dict[str, Any]


def _rule1(step: Rewrite) -> Iterator[tuple[Query, Query]]:
    if step.rule == "rule1":
        a, b = step.before, step.after
        assert isinstance(a, Prob) and isinstance(b, Prob)
        yield Query(a.outputs, conditions=a.inputs), Query(
            b.outputs, conditions=b.inputs
        )
    for child in step.parts:
        yield from _rule1(child)


def _moves(proof: Proof | Simplified) -> Iterator[tuple[Query, Query]]:
    if isinstance(proof, Simplified):
        yield from _rule1(proof.rewrite)
    if not isinstance(proof, (Nested, Pulled, Simplified)):
        yield from pairwise(proof.path)
    if isinstance(proof, (Nested, Pulled, Simplified, Average, Marginal)):
        yield from _moves(proof.premise)
    elif isinstance(proof, Conditional):
        yield from _moves(proof.numerator)
        yield from _moves(proof.denominator)
    elif isinstance(proof, Chain):
        for premise in proof.premises:
            yield from _moves(premise)


def _condition(a: Query, b: Query, roles: dict[str, str]) -> Criterion:
    def names(nodes: frozenset[str]) -> list[str]:
        return sorted(roles[base(v)] for v in nodes)

    x = names(a.treatments & b.treatments)
    w = names(a.conditions & b.conditions)
    z = names((a.treatments ^ b.treatments) | (a.conditions ^ b.conditions))
    sep: Criterion = dict(
        op="dsep", x=names(a.outcomes), z=z, s=x + w, bar=x, under=[]
    )
    if a.treatments == b.treatments:
        return sep
    if a.conditions != b.conditions:
        return {**sep, "under": z}
    # Rule 3 removes incoming edges to the moved vertex exactly when
    # it is not an ancestor of any conditioning vertex after cutting X.
    cut = {**sep, "bar": x + z}
    if not w:
        return cut
    (u,) = z
    anc = {
        "op": "or",
        "args": [dict(op="anc", bar=x, under=[], u=u, v=v) for v in w],
    }
    return {
        "op": "or",
        "args": [
            {"op": "and", "args": [anc, sep]},
            {"op": "and", "args": [{"op": "not", "arg": anc}, cut]},
        ],
    }


def candidate(problem: Problem, proof: Proof | Simplified) -> Criterion | None:
    """Export sufficient-condition candidates, never a necessity claim."""
    q = problem.query
    if len(q.treatments) != 1 or len(q.outcomes) != 1 or q.conditions:
        return None
    nodes = [
        *q.treatments,
        *q.outcomes,
        *sorted(problem.graph.nodes - q.treatments - q.outcomes),
    ]
    if len(nodes) > len(crit.ROLES):
        return None
    binding = dict(zip(crit.ROLES, nodes, strict=False))
    roles = {v: r for r, v in binding.items()}
    parts = []
    for a, b in _moves(proof):
        part = _condition(a, b, roles)
        if part not in parts:
            parts.append(part)
    criterion: Criterion = (
        {"op": "and", "args": parts} if parts else {"op": "true"}
    )
    crit.check(criterion, len(nodes))
    dag = expanded(problem.graph)
    if not crit.holds(
        criterion, {v: dag.parents([v]) for v in dag.nodes}, binding
    ):
        raise ValueError("Exported premises disagree with the proof graph")
    return {"binding": binding, "criterion": criterion}
