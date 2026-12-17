"""Legal expansions and their partial equations for best-first search."""

from collections.abc import Iterator
from typing import Any

from ...astar import _Plan, _Search
from ...derivation import Derivation
from ...expression import Term, render


def partial_formula(plan: _Plan) -> str:
    """Render a proof template without pretending holes are observations.

    Kernel operators avoid ambiguous dummy-variable scope in unfinished
    trees. Transport weights are selected only when a plan is complete.
    """
    if plan.rule is None:
        return f"UNRESOLVED[{plan.query}]"
    assert plan.member is not None
    if plan.rule == "base":
        body = render(Term(plan.member.outcomes, plan.member.conditions))
    elif plan.rule == "chain rule":
        body = " * ".join(f"({partial_formula(p)})" for p in plan.premises)
    else:
        premise = plan.premises[0]
        if plan.rule == "marginalization":
            variables = premise.query.outcomes - plan.member.outcomes
            operator = "Marginalize"
        else:
            variables = plan.member.conditions - premise.query.conditions
            operator = "Condition"
        body = f"{operator}[{', '.join(sorted(variables))}]({partial_formula(premise)})"
    if plan.member != plan.query:
        body = f"Transport[{plan.member} -> {plan.query}]({body})"
    return body


def _replacement(before: _Plan, after: _Plan) -> _Plan:
    while before.rule is not None:
        index = next(i for i, p in enumerate(before.premises) if p.pending)
        before, after = before.premises[index], after.premises[index]
    return after


def legal_moves(
    search: _Search, plan: _Plan
) -> Iterator[tuple[_Plan | Derivation, dict[str, Any]]]:
    """Yield each legal expansion, or the submit moves for a finished plan."""
    if plan.pending:
        query = plan.pending[0]
        for _, expanded in search.expand(plan, None):
            leaf = _replacement(plan, expanded)
            yield expanded, {
                "query": str(query),
                "rule": leaf.rule,
                "equivalent_query": str(leaf.member),
                "do_calculus_path": [str(q) for q in leaf.path],
                "premises": [str(p.query) for p in leaf.premises],
                "pending": [str(q) for q in expanded.pending],
            }
    else:
        for proof in plan.derivations():
            yield proof, {"rule": "submit", "formula": proof.formula}
