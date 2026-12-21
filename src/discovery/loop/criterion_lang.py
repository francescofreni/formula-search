"""The criterion language shared by Python and Lean.

A criterion for a shape with roles ``t, y, a, b, ...`` (role ``i`` is the
``i``-th of :data:`ROLES`) is a JSON object:

* ``{"op": "dsep", "bar": [...], "under": [...], "x": [...], "z": [...],
  "s": [...]}``: ``x`` and ``z`` are d-separated by ``s`` in the graph
  with the edges into ``bar`` and then the edges out of ``under`` removed;
* ``{"op": "anc", "bar": [...], "under": [...], "u": r, "v": r}``: ``u`` is
  an ancestor of ``v`` (or equal to it) in that mutilated graph;
* ``{"op": "and" | "or", "args": [...]}``, ``{"op": "not", "arg": ...}``,
  ``{"op": "true"}``, ``{"op": "false"}``.

All lists hold role names. The same object evaluates on a DAG of any size
under a binding of roles to nodes (:func:`holds`), compiles to the Lean
term ``IdTheory.Crit`` (:func:`to_lean`), and renders as mathematics
(:func:`render`).
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from typing import Any

ROLES = ("t", "y", "a", "b", "c", "d")

Parents = Mapping[str, frozenset[str]]


class CriterionError(ValueError):
    """A criterion that does not follow the language."""


def _roles(value: Any, k: int, field: str) -> list[str]:
    if not isinstance(value, list):
        raise CriterionError(f"{field} must be a list of roles")
    for role in value:
        _role(role, k, field)
    return list(value)


def _role(value: Any, k: int, field: str) -> str:
    if value not in ROLES[:k]:
        raise CriterionError(
            f"{field}: {value!r} is not one of {', '.join(ROLES[:k])}"
        )
    return str(value)


def _check_leaf(crit: dict[str, Any], op: str, k: int) -> set[str]:
    if op == "dsep":
        fields = {"bar", "under", "x", "z", "s"}
        for field in fields:
            _roles(crit.get(field), k, field)
        return fields
    _roles(crit.get("bar"), k, "bar")
    _roles(crit.get("under"), k, "under")
    _role(crit.get("u"), k, "u")
    _role(crit.get("v"), k, "v")
    return {"bar", "under", "u", "v"}


def check(crit: Any, k: int) -> None:
    """Raise :class:`CriterionError` unless ``crit`` is well formed for a
    shape with ``k`` roles."""
    if not isinstance(crit, dict) or "op" not in crit:
        raise CriterionError("a criterion is an object with an 'op'")
    op = crit["op"]
    if op in ("true", "false"):
        expected: set[str] = set()
    elif op in ("dsep", "anc"):
        expected = _check_leaf(crit, op, k)
    elif op in ("and", "or"):
        expected = {"args"}
        args = crit.get("args")
        if not isinstance(args, list) or not args:
            raise CriterionError(f"{op} needs a non-empty 'args' list")
        for arg in args:
            check(arg, k)
    elif op == "not":
        expected = {"arg"}
        check(crit.get("arg"), k)
    else:
        raise CriterionError(f"unknown op {op!r}")
    keys = set(crit) - {"op"}
    if keys != expected:
        raise CriterionError(
            f"{op} takes fields {sorted(expected)}, got {sorted(keys)}"
        )


# --- Graph semantics -------------------------------------------------------


def mutilate(
    parents: Parents, bar: Iterable[str], under: Iterable[str]
) -> dict[str, frozenset[str]]:
    """Remove the edges into ``bar``, then the edges out of ``under``."""
    cut_in = set(bar)
    cut_out = frozenset(under)
    return {
        v: frozenset() if v in cut_in else ps - cut_out
        for v, ps in parents.items()
    }


def ancestors(parents: Parents, nodes: Iterable[str]) -> frozenset[str]:
    """The ancestors of ``nodes``, including them."""
    seen = set(nodes)
    stack = list(seen)
    while stack:
        for p in parents[stack.pop()]:
            if p not in seen:
                seen.add(p)
                stack.append(p)
    return frozenset(seen)


def d_separated(
    parents: Parents, x: Iterable[str], z: Iterable[str], s: Iterable[str]
) -> bool:
    """``x`` and ``z`` are d-separated by ``s`` (moralization criterion;
    sets are reduced by ``s`` first and an empty side is separated)."""
    given = frozenset(s)
    xs = frozenset(x) - given
    zs = frozenset(z) - given
    if not xs or not zs:
        return True
    keep = ancestors(parents, xs | zs | given)
    adj: dict[str, set[str]] = {v: set() for v in keep}
    for v in keep:
        ps = [p for p in parents[v] if p in keep]
        for p in ps:
            adj[v].add(p)
            adj[p].add(v)
        for i, p in enumerate(ps):
            for q in ps[i + 1 :]:
                adj[p].add(q)
                adj[q].add(p)
    seen = set(xs)
    stack = list(xs)
    while stack:
        for w in adj[stack.pop()]:
            if w in given or w in seen:
                continue
            if w in zs:
                return False
            seen.add(w)
            stack.append(w)
    return True


def holds(
    crit: dict[str, Any], parents: Parents, binding: Mapping[str, str]
) -> bool:
    """Evaluate ``crit`` on the DAG ``parents`` (node -> parent set) with
    roles bound to nodes by ``binding``."""
    op = crit["op"]
    if op == "true":
        return True
    if op == "false":
        return False
    if op == "and":
        return all(holds(a, parents, binding) for a in crit["args"])
    if op == "or":
        return any(holds(a, parents, binding) for a in crit["args"])
    if op == "not":
        return not holds(crit["arg"], parents, binding)

    def nodes(roles: list[str]) -> list[str]:
        return [binding[r] for r in roles]

    graph = mutilate(parents, nodes(crit["bar"]), nodes(crit["under"]))
    if op == "dsep":
        return d_separated(
            graph, nodes(crit["x"]), nodes(crit["z"]), nodes(crit["s"])
        )
    return binding[crit["u"]] in ancestors(graph, [binding[crit["v"]]])


# --- Lean and rendering ----------------------------------------------------


def _lean_list(roles: list[str]) -> str:
    return "[" + ", ".join(str(ROLES.index(r)) for r in roles) + "]"


def to_lean(crit: dict[str, Any]) -> str:
    """The Lean term of type ``IdTheory.Crit k``."""
    op = crit["op"]
    if op == "true":
        return ".tt"
    if op == "false":
        return ".ff"
    if op in ("and", "or"):
        terms = [to_lean(a) for a in crit["args"]]
        out = terms[-1]
        for term in reversed(terms[:-1]):
            out = f"(.{op} {term} {out})"
        return out
    if op == "not":
        return f"(.not {to_lean(crit['arg'])})"
    mut = f"⟨{_lean_list(crit['bar'])}, {_lean_list(crit['under'])}⟩"
    if op == "dsep":
        return (
            f"(.dsep {mut} {_lean_list(crit['x'])} {_lean_list(crit['z'])} "
            f"{_lean_list(crit['s'])})"
        )
    return f"(.anc {mut} {ROLES.index(crit['u'])} {ROLES.index(crit['v'])})"


def _graph(crit: dict[str, Any]) -> str:
    parts = []
    if crit["bar"]:
        parts.append("bar " + ",".join(r.upper() for r in crit["bar"]))
    if crit["under"]:
        parts.append("under " + ",".join(r.upper() for r in crit["under"]))
    return "G" if not parts else "G[" + "; ".join(parts) + "]"


def _set(roles: list[str]) -> str:
    return "{" + ", ".join(r.upper() for r in roles) + "}"


def render(crit: dict[str, Any]) -> str:
    """A readable rendering, such as ``(Y ⊥ T | A in G[under T])``."""
    op = crit["op"]
    if op == "true":
        return "true"
    if op == "false":
        return "false"
    if op in ("and", "or"):
        sep = " ∧ " if op == "and" else " ∨ "
        return "(" + sep.join(render(a) for a in crit["args"]) + ")"
    if op == "not":
        return "¬" + render(crit["arg"])
    if op == "dsep":
        return (
            f"({_set(crit['x'])} ⊥ {_set(crit['z'])} | {_set(crit['s'])} "
            f"in {_graph(crit)})"
        )
    return f"({crit['u'].upper()} ∈ An({crit['v'].upper()}) in {_graph(crit)})"
