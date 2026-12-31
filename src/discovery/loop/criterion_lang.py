"""The criterion language shared by Python and Lean.

A criterion for a shape with roles ``t, y, a, b, ...`` (role ``i`` is the
``i``-th of :data:`ROLES`) is a JSON object:

* ``{"op": "dsep", "bar": [...], "under": [...], "x": [...], "z": [...],
  "s": [...]}``: ``x`` and ``z`` are d-separated by ``s`` in the graph
  with the edges into ``bar`` and then the edges out of ``under`` removed;
* ``{"op": "anc", "bar": [...], "under": [...], "u": r, "v": r}``: ``u`` is
  an ancestor of ``v`` (or equal to it) in that mutilated graph;
* ``{"op": "and" | "or", "args": [...]}``, ``{"op": "not", "arg": ...}``,
  ``{"op": "true"}``, ``{"op": "false"}``;
* ``{"op": "some", "part": i, "arg": ...}``: some part of the ``i``-th
  summed role (counted after ``t`` and ``y``) satisfies ``arg``, whose last
  role is this part. With ``"empties": {"role": r, "rule": ...}`` the
  variables of ``r`` can also leave one at a time until none is left
  (:func:`_empties`). This op is allowed only as a rule by which variables
  leave a role, or as one of its alternatives (:func:`alternatives`), and
  only for roles bound to sets.

All lists hold role names. The same object evaluates on a DAG of any size
under a binding of roles to nodes (:func:`holds`), compiles to the Lean
term ``IdTheory.Crit`` (:func:`to_lean`), and renders as mathematics
(:func:`render`).
"""

from __future__ import annotations

import itertools
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from typing import Any

ROLES = ("t", "y", "a", "b", "c", "d", "e", "f", "g", "h")

Parents = Mapping[str, frozenset[str]]
Sets = dict[str, tuple[str, ...]]
# Each nested step has its own condition on the same graph.
Key = tuple[tuple[int, ...], tuple[frozenset[str], ...]]
Known = dict[Key, bool]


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


def alternatives(rule: dict[str, Any]) -> list[dict[str, Any]]:
    """The alternatives of a rule by which variables leave a role."""
    return list(rule["args"]) if rule.get("op") == "or" else [rule]


def has_parts(rule: dict[str, Any]) -> bool:
    """Whether a rule has an alternative about parts of roles."""
    return any(a.get("op") == "some" for a in alternatives(rule))


def check_rule(rule: Any, k: int) -> None:
    """:func:`check` for a rule by which variables leave a role."""
    if not isinstance(rule, dict) or not has_parts(rule):
        check(rule, k)
        return
    for case in alternatives(rule):
        if case.get("op") != "some":
            check(case, k)
            continue
        if set(case) - {"empties"} != {"op", "part", "arg"}:
            raise CriterionError("some takes 'part', 'arg' and 'empties'")
        if case["part"] not in range(k - 2):
            raise CriterionError("'part' is the index of a summed role")
        check(case["arg"], k + 1)
        if "empties" in case:
            _role(case["empties"]["role"], k + 1, "role")
            check(case["empties"]["rule"], k + 2)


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


def holds_sets(
    crit: dict[str, Any],
    parents: Parents,
    binding: Mapping[str, Iterable[str]],
) -> bool:
    """Evaluate ``crit`` with every role bound to a set of nodes.

    A list of roles stands for the union of their sets, and ``u`` is an
    ancestor of ``v`` when some node of ``u`` is an ancestor of (or equal
    to) some node of ``v``. An empty role is separated from everything and
    is an ancestor of nothing. With one node per role this is
    :func:`holds`.
    """
    op = crit["op"]
    if op == "true":
        return True
    if op == "false":
        return False
    if op == "and":
        return all(holds_sets(a, parents, binding) for a in crit["args"])
    if op == "or":
        return any(holds_sets(a, parents, binding) for a in crit["args"])
    if op == "not":
        return not holds_sets(crit["arg"], parents, binding)
    if op == "some":
        sets = {r: tuple(vs) for r, vs in binding.items()}
        return any(
            holds_sets(crit["arg"], parents, kept)
            and (
                "empties" not in crit
                or _empties(crit["empties"], parents, kept)
            )
            for kept in _split(sets, [crit["part"]])
        )

    def nodes(roles: list[str]) -> list[str]:
        return [v for r in roles for v in binding[r]]

    graph = mutilate(parents, nodes(crit["bar"]), nodes(crit["under"]))
    if op == "dsep":
        return d_separated(
            graph, nodes(crit["x"]), nodes(crit["z"]), nodes(crit["s"])
        )
    return not ancestors(graph, binding[crit["v"]]).isdisjoint(
        binding[crit["u"]]
    )


def _cancels(
    cancel: Mapping[str, Any],
    parents: Parents,
    sets: Mapping[str, tuple[str, ...]],
) -> bool:
    """The second case of :func:`holds_pruned`."""
    count = len(cancel["drops"][0])
    roles, last = ROLES[2 : 2 + count], ROLES[2 + count]
    summed = count - len(cancel["parts"])
    seen: set[tuple[bool, tuple[tuple[str, ...], ...]]] = set()

    def ends(side: int, sets: dict[str, tuple[str, ...]]) -> bool:
        then = cancel["then"][side]
        return not any(sets[r] for r in roles[summed:]) and holds_condition(
            then, parents, {r: sets[r] for r in ROLES[: 2 + summed]}
        )

    def search(treated: bool, sets: dict[str, tuple[str, ...]]) -> bool:
        key = (treated, tuple(sets[r] for r in roles))
        if key in seen:
            return False
        seen.add(key)
        side = 0 if treated else 1
        if ends(side, sets):
            return True
        if (
            treated
            and holds_sets(cancel["leave"], parents, sets)
            and search(False, sets)
        ):
            return True
        return any(
            holds_sets(drop, parents, {**rest, last: (v,)})
            and search(treated, rest)
            for role, drop in zip(roles, cancel["drops"][side], strict=True)
            for v, rest in _without_one(sets, role)
        )

    return any(
        holds_sets(cancel["when"], parents, kept) and search(True, kept)
        for kept in _split(sets, cancel["parts"])
    )


def holds_condition(
    condition: Mapping[str, Any],
    parents: Parents,
    binding: Mapping[str, Iterable[str]],
    known: Known | None = None,
    path: tuple[int, ...] = (),
) -> bool:
    """:func:`holds_pruned` for a condition stored as a dictionary with
    ``criterion``, ``drops`` and optional ``cancel``, ``via``, ``joint``
    and ``moves``."""
    return holds_pruned(
        condition["criterion"],
        condition["drops"],
        parents,
        binding,
        condition.get("cancel"),
        condition.get("via", ()),
        condition.get("joint", ()),
        known,
        condition.get("moves", ()),
        path,
    )


def _holds_via(
    step: Mapping[str, Any],
    parents: Parents,
    sets: Mapping[str, tuple[str, ...]],
    known: Known,
    path: tuple[int, ...],
) -> bool:
    """Whether the formula takes the value of a simpler one by ``step``.

    A part of each summed role in ``step["parts"]`` (at most two) becomes a
    further role after the others. The parts have to satisfy
    ``step["when"]``, and the condition ``step["then"]`` has to hold for the
    simpler formula, whose ``i``-th summed role is the union of the roles
    ``step["roles"][i]``. With ``step["rule"]``, one role also has to be
    removable: see :func:`_empties`."""
    for kept in _split(sets, step["parts"]):
        if holds_sets(step["when"], parents, kept) and (
            "rule" not in step or _empties(step, parents, kept)
        ):
            target = {"t": sets["t"], "y": sets["y"]}
            for role, union in zip(ROLES[2:], step["roles"], strict=False):
                target[role] = tuple(v for r in union for v in kept[r])
            if holds_condition(step["then"], parents, target, known, path):
                return True
    return False


def _empties(
    step: Mapping[str, Any],
    parents: Parents,
    sets: Mapping[str, tuple[str, ...]],
) -> bool:
    """Whether the variables of the role ``step["role"]`` can be removed one
    at a time, down to the empty set, by ``step["rule"]``, a criterion about
    the remaining sets and, as its last role, the variable."""
    role, last = step["role"], ROLES[len(sets)]
    return not sets[role] or any(
        holds_sets(step["rule"], parents, {**rest, last: (v,)})
        and _empties(step, parents, rest)
        for v, rest in _without_one(sets, role)
    )


def _joint_rests(
    step: Mapping[str, Any],
    parents: Parents,
    sets: Mapping[str, tuple[str, ...]],
) -> Iterator[dict[str, tuple[str, ...]]]:
    """What is left when a part of each role in ``step["parts"]`` leaves.

    The parts are further roles after the others. They have to satisfy
    ``step["when"]``, and one role has to be removable: see
    :func:`_empties`."""
    for kept in _split(sets, step["parts"]):
        rest = {r: kept[r] for r in sets}
        if (
            rest != dict(sets)
            and holds_sets(step["when"], parents, kept)
            and _empties(step, parents, kept)
        ):
            yield rest


def check_move(step: Any, k: int) -> None:
    """:func:`check` for a step of ``moves`` of a shape with ``k`` roles."""
    if set(step) - {"empties"} != {"take", "part", "when", "roles"}:
        raise CriterionError("a move takes 'take', 'part', 'when', 'roles'")
    if step["take"] not in ("one", "part"):
        raise CriterionError("'take' is 'one' or 'part'")
    if step["part"] not in range(k - 2) or len(step["roles"]) != k - 2:
        raise CriterionError(
            "a move goes from a summed role to the same roles"
        )
    check(step["when"], k + 1)
    if step.get("empties") and step["take"] == "one":
        raise CriterionError("only a move of a part can empty roles")
    for ends in step.get("empties", ()):
        _role(ends["role"], k + 1, "role")
        check(ends["rule"], k + 2)
    placed = sorted(r for union in step["roles"] for r in union)
    if placed != list(ROLES[2 : k + 1]):
        raise CriterionError("a move gives every variable one role")


def _moved(
    step: Mapping[str, Any],
    parents: Parents,
    sets: Mapping[str, tuple[str, ...]],
) -> Iterator[dict[str, tuple[str, ...]]]:
    """The bindings after one variable (``step["take"] == "one"``) or a
    non-empty part of the summed role ``step["part"]`` changed its role.

    It becomes a further role after the others, and these satisfy
    ``step["when"]``. Each ``{"role": r, "rule": ...}`` in
    ``step["empties"]`` has to be removable: see :func:`_empties`. The new
    ``i``-th summed role is the union of the roles ``step["roles"][i]``."""
    last = ROLES[len(sets)]
    kept_sets: Iterable[dict[str, tuple[str, ...]]] = (
        _parts(sets, step["part"], last)
        if step["take"] == "part"
        else (
            {**rest, last: (v,)}
            for v, rest in _without_one(sets, ROLES[2 + step["part"]])
        )
    )
    for kept in kept_sets:
        if (
            kept[last]
            and holds_sets(step["when"], parents, kept)
            and all(
                _empties(e, parents, kept) for e in step.get("empties", ())
            )
        ):
            moved = {"t": sets["t"], "y": sets["y"]}
            for role, union in zip(ROLES[2:], step["roles"], strict=False):
                moved[role] = tuple(v for r in union for v in kept[r])
            yield moved


def _split(
    sets: Mapping[str, tuple[str, ...]], indices: Sequence[int]
) -> list[dict[str, tuple[str, ...]]]:
    """The bindings with a part of each given summed role as a new role."""
    bindings = [dict(sets)]
    for index in indices:
        last = ROLES[len(bindings[0])]
        bindings = [k for b in bindings for k in _parts(b, index, last)]
    return bindings


def _parts(
    sets: Mapping[str, tuple[str, ...]], index: int, last: str
) -> Iterator[dict[str, tuple[str, ...]]]:
    """The bindings with a part of a summed role moved to ``last``."""
    role = ROLES[2 + index]
    for size in range(len(sets[role]) + 1):
        for part in itertools.combinations(sets[role], size):
            rest = tuple(v for v in sets[role] if v not in part)
            yield {**sets, role: rest, last: part}


def _without_one(
    sets: Mapping[str, tuple[str, ...]], role: str
) -> Iterator[tuple[str, dict[str, tuple[str, ...]]]]:
    for v in sets[role]:
        yield v, {**sets, role: tuple(u for u in sets[role] if u != v)}


def _reaches(
    start: Sets,
    ends: Callable[[Sets], bool],
    after: Callable[[Sets], Iterator[Sets]],
    key_of: Callable[[Sets], Key],
    known: Known,
) -> bool:
    """Whether ``ends`` holds for a binding reached from ``start``. Moves can
    lead back to a binding, so every one is visited once."""
    seen: set[Key] = set()
    stack = [start]
    while stack:
        now = stack.pop()
        key = key_of(now)
        if key in seen:
            continue
        if key in known:
            if known[key]:
                return True
            continue
        seen.add(key)
        if ends(now):
            return True
        stack.extend(after(now))
    # Only an exhausted search rules out every visited binding.
    known.update(dict.fromkeys(seen, False))
    return False


def _changed(
    moves: Sequence[Mapping[str, Any]],
    joint: Sequence[Mapping[str, Any]],
    drops: Sequence[dict[str, Any]],
    parents: Parents,
    sets: Sets,
) -> Iterator[Sets]:
    """The bindings after one move, joint removal or removal."""
    for step in moves:
        yield from _moved(step, parents, sets)
    for step in joint:
        yield from _joint_rests(step, parents, sets)
    last = ROLES[len(sets)]
    for role, drop in zip(ROLES[2:], drops, strict=False):
        for v, rest in _without_one(sets, role):
            if holds_sets(drop, parents, {**rest, last: (v,)}):
                yield rest


def holds_pruned(
    crit: dict[str, Any],
    drops: Sequence[dict[str, Any]],
    parents: Parents,
    binding: Mapping[str, Iterable[str]],
    cancel: Mapping[str, Any] | None = None,
    via: Sequence[Mapping[str, Any]] = (),
    joint: Sequence[Mapping[str, Any]] = (),
    known: Known | None = None,
    moves: Sequence[Mapping[str, Any]] = (),
    path: tuple[int, ...] = (),
) -> bool:
    """Whether ``crit`` holds after removing variables one at a time.

    ``drops[i]`` says when a variable may leave the ``i``-th summed role
    (the roles after ``t`` and ``y``). It is a criterion about the remaining
    sets and, as one more role after them, the variable itself.

    ``cancel`` gives a second way to succeed, for a ratio whose treatment
    factor cancels (``IdTheory.SetCancel``). A part of each summed role in
    ``cancel["parts"]`` is shared and becomes a further role, and these
    satisfy ``cancel["when"]``. The variables of the outcome factor then leave one at a time
    by ``cancel["drops"]`` (with and without the treatment, which leaves by
    ``cancel["leave"]``). When no shared variable is left, the condition
    ``cancel["then"]`` of the simpler formula has to hold.

    Every step of ``via`` is one more way, for a formula that takes the
    value of a simpler one: see :func:`_holds_via`.

    Every step of ``joint`` lets parts of the summed roles leave together,
    any number of times: see :func:`_joint_rests`.

    Every step of ``moves`` lets variables change their role, any number of
    times and in any order with the removals: see :func:`_moved`.

    ``known`` keeps the answers for the sets visited on the way. Calls with
    the same condition, graph, treatment and outcome may share it.
    """
    summed = ROLES[2 : 2 + len(drops)]
    answers: Known = {} if known is None else known

    def key_of(sets: Sets) -> Key:
        return path, tuple(frozenset(sets[r]) for r in summed)

    def search(sets: Sets) -> bool:
        key = key_of(sets)
        if key not in answers:
            answers[key] = (
                _reaches(sets, ends, after, key_of, answers)
                if moves
                else ends(sets) or any(search(rest) for rest in after(sets))
            )
        return answers[key]

    def ends(sets: Sets) -> bool:
        return (
            holds_sets(crit, parents, sets)
            or (cancel is not None and _cancels(cancel, parents, sets))
            or any(
                _holds_via(step, parents, sets, answers, (*path, i))
                for i, step in enumerate(via)
            )
        )

    def after(sets: Sets) -> Iterator[Sets]:
        return _changed(moves, joint, drops, parents, sets)

    start = {r: tuple(binding[r]) for r in ("t", "y", *summed)}
    return search(start)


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


def _indices(crit: dict[str, Any]) -> set[int]:
    """The indices of the roles that a criterion mentions."""
    found: set[int] = set()
    for key, value in crit.items():
        if key in ("bar", "under", "x", "z", "s"):
            found |= {ROLES.index(r) for r in value}
        elif key in ("u", "v"):
            found.add(ROLES.index(value))
        elif key == "arg":
            found |= _indices(value)
        elif key == "args":
            found |= {i for a in value for i in _indices(a)}
    return found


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
    if op == "some":
        ends = crit.get("empties")
        last = max(_indices(crit["arg"]))
        text = (
            f"for some part {ROLES[last].upper()} of "
            f"{ROLES[2 + crit['part']].upper()}: {render(crit['arg'])}"
        )
        if ends is not None:
            text += (
                f" and {ends['role'].upper()} can be emptied one variable "
                f"{ROLES[last + 1].upper()} at a time by "
                f"{render(ends['rule'])}"
            )
        return f"({text})"
    if op == "dsep":
        return (
            f"({_set(crit['x'])} ⊥ {_set(crit['z'])} | {_set(crit['s'])} "
            f"in {_graph(crit)})"
        )
    return f"({crit['u'].upper()} ∈ An({crit['v'].upper()}) in {_graph(crit)})"
