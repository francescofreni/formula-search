"""Render mathematical steps from the same proof tree used by the Lean emitter."""

from collections.abc import Iterable, Iterator
from itertools import pairwise

from ..docalculus import Query
from ..graph import ADMG
from .ir import Div, LeanExpr, One, Prob, Sum, base, free
from .search import (
    Average,
    Base,
    Chain,
    Conditional,
    Marginal,
    Nested,
    Proof,
    Pulled,
    Simplified,
)
from .simplify import Rewrite


def names(group: Iterable[str]) -> str:
    return ", ".join(sorted(group)) or "∅"


def expression(expr: LeanExpr, scope: dict[str, str] | None = None) -> str:
    """Show ratios explicitly and distinguish bound copies from free variables."""
    scope = scope if scope is not None else {v: v for v in free(expr)}
    if isinstance(expr, One):
        return "1"
    if isinstance(expr, Prob):
        given = names(scope[v] for v in expr.inputs)
        bar = f" | {given}" if expr.inputs else ""
        return f"p({names(scope[v] for v in expr.outputs)}{bar})"
    if isinstance(expr, Sum):
        local = scope.copy()
        for v in sorted(expr.variables):
            label = v
            while label in local.values():
                label += "'"
            local[v] = label
        over = names(local[v] for v in expr.variables)
        return f"Σ_{{{over}}} [{expression(expr.body, local)}]"
    if isinstance(expr, Div):
        return f"({expression(expr.numerator, scope)}) / ({expression(expr.denominator, scope)})"
    return f"{expression(expr.left, scope)} · {expression(expr.right, scope)}"


def separation(
    y: Iterable[str], z: Iterable[str], given: Iterable[str]
) -> str:
    return f"{names(y)} ⟂ {names(z)} | {names(given)}"


def _move(graph: ADMG, a: Query, b: Query) -> str:
    moved = a.treatments ^ b.treatments
    x = a.treatments & b.treatments
    w = a.conditions & b.conditions
    cuts = [f"incoming edges to {names(x)}"] if x else []
    explanation = ""
    if a.conditions != b.conditions:
        rule = "Rule 2 (exchange action and observation)"
        cuts.append(f"outgoing edges from {names(moved)}")
    else:
        rule = "Rule 3 (insert or delete an action)"
        removed = moved - graph.mutilated(into=x).ancestors(w)
        if removed:
            cuts.append(f"incoming edges to {names(removed)}")
        if w:
            relation = "is not" if removed else "is"
            context = (
                f"After cutting incoming edges to `{names(x)}`"
                if x
                else "In the original graph"
            )
            explanation = f"{context}, `{names(moved)}` {relation} an ancestor of a node in `{names(w)}`. "
    where = (
        "after removing " + " and ".join(cuts)
        if cuts
        else "in the original graph"
    )
    fact = separation(a.outcomes, moved, x | w)
    return (
        f"**{rule}.** {explanation}We have `{fact}` {where}, so `{a} = {b}`."
    )


_REASONS = {
    "chain": "Split the joint probability by the chain rule",
    "marg": "Marginalize the indicated output (a normalized kernel sums to one)",
    "sum_mul": "Move the factor independent of the summation index outside the sum",
    "sum_union": "Split a joint sum into nested finite sums",
    "sum_comm": "Exchange the finite sums",
    "perm": "Rearrange the product, dropping any factors of one",
    "cancel": "Cancel the common positive factor",
    "div_self": "Divide a positive expression by itself",
}


def _rewrites(step: Rewrite) -> Iterator[str]:
    if step.trivial:
        return
    if step.rule in {"trans", "sum", "div", "mul"}:
        for part in step.parts:
            yield from _rewrites(part)
        return
    reverse = step.rule == "symm"
    forward = step.parts[0] if reverse else step
    if forward.rule == "rule1":
        a, b = forward.before, forward.after
        assert isinstance(a, Prob) and isinstance(b, Prob)
        fact = separation(
            map(base, a.outputs),
            map(base, a.inputs - b.inputs),
            map(base, b.inputs),
        )
        action = "insert" if reverse else "delete"
        reason = f"Apply Rule 1 ({action} an observation), since `{fact}` in the original graph"
    elif reverse:
        reason = {
            "chain": "Join the two factors by the chain rule",
            "sum_mul": "Move the independent factor inside the finite sum",
            "sum_union": "Combine the nested sums over disjoint indices",
        }[forward.rule]
    else:
        reason = _REASONS[step.rule]
    yield f"{reason}: `{expression(step.before)} = {expression(step.after)}`."


def _children(proof: Proof) -> tuple[Proof, ...]:
    if isinstance(proof, (Pulled, Nested, Marginal, Average)):
        return (proof.premise,)
    if isinstance(proof, Chain):
        return proof.premises
    if isinstance(proof, Conditional):
        return proof.numerator, proof.denominator
    return ()


def _reason(proof: Proof) -> str:
    match proof:
        case Base():
            return "This leaves the observational kernel"
        case Marginal():
            return f"Sum the joint law over `{names(proof.expr.variables)}`"
        case Chain():
            terms = " · ".join(str(p.query) for p in proof.premises)
            return f"Use the chain rule `{proof.path[-1]} = {terms}` and substitute the factors"
        case Conditional():
            return f"Condition by dividing `{proof.numerator.query}` by its positive marginal `{proof.denominator.query}`"
        case Average():
            return (
                f"The query is constant in `{names(proof.weight.outputs)}`. "
                f"Average it with `{expression(proof.weight)}`, which sums to one"
            )
        case Pulled():
            return "Restore the original sum by moving constant factors inside and recombining joint terms"
        case Nested():
            return "Combine the nested finite sums over the same indices"


def derivation(graph: ADMG, proof: Proof | Simplified) -> str:
    """Explain the proof bottom up, reusing earlier numbered conclusions."""
    lines = [
        "## Derivation",
        "Here `⟂` denotes graphical separation and `∅` the empty set. A prime denotes a summed copy.",
    ]
    if isinstance(proof, Simplified):
        steps = list(dict.fromkeys(_rewrites(proof.rewrite)))
        if steps:
            lines.append("### Rewrite the formula")
            lines.append(
                f"Writing conditional divisions as ratios gives `{expression(proof.expr)}`."
            )
            lines.append(
                "Apply each local equality wherever it occurs, including inside sums and on both sides of a quotient:"
            )
            lines.extend(f"{i}. {step}" for i, step in enumerate(steps, 1))
        lines.append(
            f"The expression to derive is `{expression(proof.premise.expr)}`."
        )
        proof = proof.premise
    labels: dict[Proof, int] = {}

    def visit(node: Proof) -> int:
        if node in labels:
            return labels[node]
        children = [str(visit(p)) for p in _children(node)]
        number = len(labels) + 1
        labels[node] = number
        lines.append(f"### Step {number}: `{node.query}`")
        if not isinstance(node, (Pulled, Nested)):
            lines.extend(_move(graph, a, b) for a, b in pairwise(node.path))
            if isinstance(node, Base) and len(node.path) == 2:
                return number
        refs = (
            " (using " + ", ".join(f"step {i}" for i in children) + ")"
            if children
            else ""
        )
        lines.append(
            f"{_reason(node)}{refs}:\n\n`{node.query} = {expression(node.expr)}`."
        )
        return number

    visit(proof)
    return "\n\n".join(lines)
