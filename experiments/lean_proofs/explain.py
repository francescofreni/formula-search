"""Explain concrete applications of the archived sufficiency theorems."""

from itertools import combinations
from typing import Any

from discovery.loop import criterion_lang as crit
from formula_search.graph import ADMG
from formula_search.lean.explain import expression, names, separation

from .archive import NAMES, Shape, expanded, rename


def _witness(
    c: dict[str, Any],
    parents: crit.Parents,
    roles: dict[str, str],
    truth: bool = True,
) -> list[dict[str, Any]]:
    """Keep all required conjuncts and one sufficient branch at each choice."""
    op = c["op"]
    if op == "not":
        return _witness(c["arg"], parents, roles, not truth)
    if op not in ("and", "or"):
        return [c]
    parts = [
        _witness(arg, parents, roles, truth)
        for arg in c["args"]
        if crit.holds(arg, parents, roles) == truth
    ]
    if (op == "and") == truth:
        return [atom for group in parts for atom in group]
    return min(parts, key=len)


def _component(
    parents: crit.Parents, x: set[str], z: set[str], given: set[str]
) -> set[str]:
    """Reachable vertices after moralizing and removing the conditioning set."""
    keep = crit.ancestors(parents, x | z | given)
    adj: dict[str, set[str]] = {v: set() for v in keep}
    for child in keep:
        for a, b in combinations(parents[child] | {child}, 2):
            adj[a].add(b)
            adj[b].add(a)
    seen = x - given
    pending = list(seen)
    while pending:
        new = adj[pending.pop()] - given - seen
        pending.extend(new)
        seen.update(new)
    return seen


def _fact(
    c: dict[str, Any], parents: crit.Parents, roles: dict[str, str]
) -> str:
    def nodes(key: str) -> set[str]:
        return {roles[r] for r in c[key]}

    bar, under = nodes("bar"), nodes("under")
    cuts = []
    if bar:
        cuts.append(f"incoming edges to `{names(bar)}`")
    if under:
        cuts.append(f"outgoing edges from `{names(under)}`")
    where = (
        "Remove " + " and ".join(cuts) + ". "
        if cuts
        else "Use the original graph. "
    )
    graph = crit.mutilate(parents, bar, under)
    if c["op"] == "anc":
        u, v = roles[c["u"]], roles[c["v"]]
        ancestors = crit.ancestors(graph, [v])
        relation = "is" if u in ancestors else "is not"
        return f"{where}The ancestors of `{v}`, including itself, are `{names(ancestors)}`. Thus `{u}` {relation} an ancestor of `{v}`."
    x, z, s = nodes("x"), nodes("z"), nodes("s")
    component = _component(graph, x, z, s)
    conclusion = "fails" if component & z else "holds"
    return (
        f"{where}After conditioning on `{names(s)}`, the vertices reachable from "
        f"`{names(x)}` in the ancestral moral graph are `{names(component)}`. "
        f"So `{separation(x, z, s)}` {conclusion}."
    )


def application(graph: ADMG, shape: Shape, binding: tuple[str, ...]) -> str:
    """Prove the concrete instance using the archived theorem as a lemma."""
    roles = dict(zip(crit.ROLES, binding, strict=False))
    dag = expanded(graph)
    parents = {v: dag.parents([v]) for v in dag.nodes}
    bound = rename(shape.expr, dict(zip(NAMES, binding, strict=False)))
    facts = _witness(shape.criterion, parents, roles)
    labels = ", ".join(f"{r.upper()} = {v}" for r, v in roles.items())
    lines = [
        "## Apply the identification theorem",
        f"Use `{shape.name}.sufficient` with `{labels}`. The roles are distinct. "
        f"The formula in this instance is `{expression(bound)}`. "
        "Here Σ denotes finite summation and a prime marks a bound copy.",
        f"The order `{', '.join(dag.topological_order())}` places each parent before its children, so the graph is acyclic.",
        "## Verify a sufficient branch",
        "For each separation test, retain the tested vertices, the conditioning set and their ancestors. "
        "Connect co-parents, forget arrow directions, then remove the conditioning vertices. "
        "Separation holds when no vertex on the other side is reachable. `∅` denotes the empty set.",
    ]
    lines.extend(
        f"{i}. {_fact(c, parents, roles)}" for i, c in enumerate(facts, 1)
    )
    lines.extend(
        [
            "## Substitute the formula",
            f"These facts satisfy the criterion of `{shape.name}`. Its sufficiency theorem "
            f"therefore identifies `p({binding[1]} | do({binding[0]}))` with `{expression(bound)}`. "
            "`IdTheory.Bridge.doCalculusAll` supplies the three do-calculus rules from PearlDoCalculus.",
            "The submitted expression agrees with this instance after translating the bound variables and sums. "
            "Lean checks equality of the evaluated products using associativity and commutativity.",
            f"<details><summary>Full criterion in template roles</summary>\n\n`{crit.render(shape.criterion)}`\n\n</details>",
        ]
    )
    return "\n\n".join(lines)
