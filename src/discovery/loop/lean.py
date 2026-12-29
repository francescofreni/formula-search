"""Lean statements for a shape, and the independent check of a proof.

The orchestrator writes the statement: the shape ``F`` and the criterion
``C`` as Lean definitions. The reasoning model writes only the proof body.
A check assembles

    trusted header (imports, F, C) + proof body + trusted footer

where the footer re-states the theorem's type (``example : Sufficient F C
:= sufficient``), derives the same statement for every ADMG
(``example : SufficientMixed F C := Sufficient.mixed sufficient``) and
prints the theorem's axioms. A proof is accepted only when the
file compiles, the body uses no banned construct, and the axioms are among
``propext``, ``Classical.choice`` and ``Quot.sound``. ``native_decide``
(the axiom ``Lean.ofReduceBool``) is reported as flagged, not accepted.

With ``drops``, one criterion per summed role, the statement is about sets
of variables (``IdTheory.SetFormula``): the criterion holds after removing
variables one at a time, where ``drops[i]`` says when a variable, its last
role, may leave the ``i``-th summed role. ``F`` is then a ``Formula``.
A ``cancel`` adds a second case to such a condition
(``IdTheory.SetCancel``): the treatment factor of a ratio cancels, and the
condition of a simpler formula holds. The steps of ``via``
(``IdTheory.SetVia``) add cases in which the whole formula takes the value
of a simpler one. ``joint`` (``IdTheory.SetJoint``), at most one step, lets
parts of two summed roles leave together. A rule by which variables leave
may also be about some part of a role (``IdTheory.SetPart``).
"""

from __future__ import annotations

import os
import re
import subprocess
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Protocol

from discovery.loop import criterion_lang


class Term(Protocol):
    """A factorization term ``sum_S prod P(V | C_V)`` over ``T, Y`` and
    the summed variables (such as
    ``experiments.linear_id_nontrivial.terms.Term``)."""

    @property
    def summed(self) -> tuple[str, ...]: ...

    @property
    def factors(self) -> tuple[tuple[str, tuple[str, ...]], ...]: ...


@dataclass(frozen=True)
class Shape:
    """A plain :class:`Term`."""

    summed: tuple[str, ...]
    factors: tuple[tuple[str, tuple[str, ...]], ...]

    @staticmethod
    def from_json(data: dict[str, Any]) -> Shape:
        return Shape(
            tuple(data["summed"]),
            tuple((v, tuple(c)) for v, c in data["factors"]),
        )


@dataclass(frozen=True)
class Nested:
    """A formula with nested sums or ratios, as written by
    ``id_formulas.expressions.Expr.to_dict``. A sum rebinds its variables,
    so a copy of the treatment is a sum over ``T``. ``summed`` lists the
    summed variables other than ``T`` and ``Y``."""

    data: dict[str, Any]

    @property
    def summed(self) -> tuple[str, ...]:
        return tuple(sorted(_bound(self.data) - {"T", "Y"}))


def _bound(data: dict[str, Any]) -> set[str]:
    kind = data["type"]
    if kind == "prob":
        return set()
    if kind == "product":
        return set().union(*(_bound(f) for f in data["factors"]))
    if kind == "sum":
        return set(data["over"]) | _bound(data["body"])
    if kind == "ratio":
        return _bound(data["numerator"]) | _bound(data["denominator"])
    raise ValueError(f"unknown expression type {kind!r}")


def shape_from_json(data: dict[str, Any]) -> Shape | Nested:
    """The stored formula of a shape: a factorization term, or an
    expression (which has a ``type``)."""
    return Nested(data) if "type" in data else Shape.from_json(data)


def render_nested(data: dict[str, Any]) -> str:
    """An expression in plain text; the copies in a sum over ``T`` or ``Y``
    are written like the variable they shadow."""
    kind = data["type"]
    if kind == "prob":
        given = ", ".join(v.lower() for v in data["given"])
        target = ", ".join(v.lower() for v in data["target"])
        return f"P({target} | {given})" if given else f"P({target})"
    if kind == "product":
        return " ".join(render_nested(f) for f in data["factors"])
    if kind == "sum":
        over = ", ".join(v.lower() for v in data["over"])
        return f"(sum_{{{over}}} {render_nested(data['body'])})"
    return (
        f"({render_nested(data['numerator'])}) / "
        f"({render_nested(data['denominator'])})"
    )


def nested_lean(data: dict[str, Any], index: dict[str, int]) -> str:
    """The Lean term of type ``Formula (Fin (k + 2))``."""

    def finset(names: Sequence[str]) -> str:
        return _finset(sorted(names, key=index.__getitem__), index)

    kind = data["type"]
    if kind == "prob":
        if len(data["target"]) != 1:
            raise ValueError("a conditional has one variable on its left")
        (v,) = data["target"]
        return f"(.prob {index[v]} {finset(data['given'])})"
    if kind == "product":
        *first, last = [nested_lean(f, index) for f in data["factors"]]
        for factor in reversed(first):
            last = f"(.mul {factor} {last})"
        return last
    if kind == "sum":
        return (
            f"(.sum {finset(data['over'])} {nested_lean(data['body'], index)})"
        )
    if kind == "ratio":
        return (
            f"(.div {nested_lean(data['numerator'], index)} "
            f"{nested_lean(data['denominator'], index)})"
        )
    raise ValueError(f"unknown expression type {kind!r}")


def render_term(term: Term | Nested) -> str:
    """``sum_{a} P(a) P(y | a, t)``."""
    if isinstance(term, Nested):
        return render_nested(term.data)
    body = " ".join(
        (
            f"P({v.lower()} | {', '.join(u.lower() for u in sorted(c))})"
            if c
            else f"P({v.lower()})"
        )
        for v, c in term.factors
    )
    if not term.summed:
        return body
    return f"sum_{{{', '.join(v.lower() for v in term.summed)}}} {body}"


DIRECTIONS = ("sufficient", "necessary")
STATEMENTS = {"sufficient": "Sufficient", "necessary": "Necessary"}
# The Lean module with the formulas of :class:`Nested` shapes.
NESTED_MODULE = "IdTheory.Formula"
# The Lean module with the statements for sets of variables.
SET_MODULE = "IdTheory.SetFormula"
# The Lean module with the conditions of a cancelling factor.
CANCEL_MODULE = "IdTheory.SetCancel"
CANCEL_TWO_MODULE = "IdTheory.SetCancelTwo"
# The Lean module with the steps to a simpler formula.
VIA_MODULE = "IdTheory.SetVia"
# The Lean module with the roles that are emptied one variable at a time.
JOINT_MODULE = "IdTheory.SetJoint"
# The Lean module with the removal rules about parts of roles.
PART_MODULE = "IdTheory.SetPart"
#: The same for the condition of parts that leave together.
JOINT_PART_MODULE = "IdTheory.SetJointPart"
# The Lean module with the variables that change their role.
MOVE_MODULE = "IdTheory.SetMove"
# The steps that split no role, one role and two roles.
VIA_STEPS = ("viaWhole", "via", "viaTwo")
Via = Sequence[dict[str, Any]]
Drops = Sequence[dict[str, Any]]
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FLAGGED_AXIOMS = frozenset({"Lean.ofReduceBool", "Lean.trustCompiler"})
BANNED = (
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "opaque",
    "macro",
    "syntax",
    "notation",
    "infix",
    "prefix",
    "postfix",
    "elab",
    "initialize",
    "debug",
    "import",
    "#exit",
    "run_cmd",
    "run_tac",
    "run_elab",
    "run_meta",
    "include_str",
    "#eval",
    "#eval!",
    "elab_rules",
    "macro_rules",
    "builtin_initialize",
    "csimp",
)
# Metaprogramming that could add declarations outside the scanned body.
BANNED_PREFIXES = ("Lean.Elab", "Lean.Parser", "Lean.Environment", "IO.")
ALLOWED_OPTIONS = (
    "maxHeartbeats",
    "maxRecDepth",
    "synthInstance.maxHeartbeats",
)
_WORD = re.compile(r"[A-Za-z_#][A-Za-z0-9_.!?']*")
_OPTION = re.compile(r"set_option\s+([A-Za-z0-9_.]+)")
# Proofs may import Mathlib and the general lemmas for necessity.
_IMPORT = re.compile(
    r"(Mathlib(\.[A-Z][A-Za-z0-9]*)+|IdTheory\.SetNecessity)\Z"
)
_AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
_NO_AXIOMS = re.compile(r"'([^']+)' does not depend on any axioms")
_ERROR = re.compile(r":\d+:\d+: error")


def shape_roles(term: Term | Nested) -> list[str]:
    """The shape's variables in role order: ``T, Y``, then the summed."""
    return ["T", "Y", *sorted(term.summed)]


def _finset(names: Sequence[str], index: dict[str, int]) -> str:
    if not names:
        return "∅"
    return "{" + ", ".join(str(index[n]) for n in names) + "}"


def term_lean(term: Term | Nested) -> str:
    """The Lean term of type ``Term (Fin (k + 2))``, or ``Formula (Fin (k +
    2))`` for a nested formula."""
    index = {v: i for i, v in enumerate(shape_roles(term))}
    if isinstance(term, Nested):
        return nested_lean(term.data, index)
    factors = ", ".join(
        f"({index[v]}, {_finset(sorted(c, key=index.__getitem__), index)})"
        for v, c in term.factors
    )
    summed = _finset(sorted(term.summed, key=index.__getitem__), index)
    return f"{{ summed := {summed}, factors := [{factors}] }}"


def as_nested(term: Term | Nested) -> Nested:
    """The formula of a shape as an expression."""
    if isinstance(term, Nested):
        return term
    body = {
        "type": "product",
        "factors": [
            {"type": "prob", "target": [v], "given": list(c)}
            for v, c in term.factors
        ],
    }
    return Nested({"type": "sum", "over": list(term.summed), "body": body})


def namespace(name: str) -> str:
    return f"IdTheory.Discovered.{name}"


def _empties_roles(via: Via) -> bool:
    """Whether a step, or a condition nested in one, empties a role."""
    return any(
        "rule" in step
        or bool(step["then"].get("joint"))
        or _empties_roles(step["then"].get("via", ()))
        for step in via
    )


def _has_moves(via: Via) -> bool:
    """Whether a condition nested in a step lets variables change roles."""
    return any(
        bool(step["then"].get("moves"))
        or _has_moves(step["then"].get("via", ()))
        for step in via
    )


def _trusted(
    nested: bool,
    drops: Drops | None,
    cancel: dict[str, Any] | None,
    via: Via,
    joint: Via,
) -> list[str]:
    """The Lean modules that a statement needs."""
    trusted = ["IdTheory", NESTED_MODULE] if nested else ["IdTheory"]
    if drops is not None:
        trusted.append(SET_MODULE)
    if cancel is not None:
        trusted.append(CANCEL_MODULE)
        if len(cancel["parts"]) == 2:
            trusted.append(CANCEL_TWO_MODULE)
    if via or any("via" in t for t in (cancel or {}).get("then", ())):
        trusted.append(VIA_MODULE)
    if joint or _empties_roles(via):
        trusted.append(JOINT_MODULE)
    if any(criterion_lang.has_parts(step["when"]) for step in joint):
        trusted.append(JOINT_PART_MODULE)
    if _has_moves(via):
        trusted.append(MOVE_MODULE)
    if drops is not None and _uses_parts(drops, via):
        if joint or cancel is not None or not via:
            raise ValueError("rules about parts need steps, and no other case")
        trusted.append(PART_MODULE)
    return trusted


def header(
    name: str,
    term: Term | Nested,
    crit: dict[str, Any],
    imports: Sequence[str] = (),
    drops: Drops | None = None,
    cancel: dict[str, Any] | None = None,
    via: Via = (),
    joint: Via = (),
) -> str:
    """The trusted header: imports and the definitions of ``F`` and ``C``,
    of ``D`` for a statement about sets, and of the whole condition ``H``
    and its parts for one with a cancelling factor."""
    k = len(term.summed)
    criterion_lang.check(crit, k + 2)
    if drops is not None:
        if len(drops) != k:
            raise ValueError("one removal criterion per summed role")
        for drop in drops:
            criterion_lang.check_rule(drop, k + 3)
        term = as_nested(term)
    nested = isinstance(term, Nested)
    kind = "Formula" if nested else "Term"
    trusted = _trusted(nested, drops, cancel, via, joint)
    lines = [*(f"import {m}" for m in [*trusted, *imports]), ""]
    lines += [
        f"namespace {namespace(name)}",
        "",
        "open IdTheory Finset",
        "",
        f"/-- The shape: {render_term(term)}. -/",
        f"def F : {kind} (Fin {k + 2}) := {term_lean(term)}",
        "",
        f"/-- The criterion: {criterion_lang.render(crit)}. -/",
        f"def C : Crit {k + 2} := {criterion_lang.to_lean(crit)}",
        "",
    ]
    if drops is not None:
        lines += _set_lines(term, drops, cancel, via, joint)
    return "\n".join(lines)


def _uses_parts(drops: Drops, via: Via) -> bool:
    """Whether a rule of a condition or of its steps is about parts."""
    return any(map(criterion_lang.has_parts, drops)) or any(
        _uses_parts(step["then"]["drops"], step["then"].get("via", ()))
        for step in via
    )


def _rules_lean(drops: Drops, arity: int) -> tuple[str, str]:
    """The Lean type and value of the removal rules, for ``arity`` roles
    with the leaving variable."""
    if not any(map(criterion_lang.has_parts, drops)):
        values = ", ".join(criterion_lang.to_lean(d) for d in drops)
        return f"Fin {len(drops)} → Crit {arity}", f"![{values}]"
    rules = [_rule_lean(drop, arity) for drop in drops]
    values = ",\n  ".join(rules)
    return f"Fin {len(drops)} → GraphCond {arity}", f"![{values}]"


def _rule_lean(rule: dict[str, Any], arity: int) -> str:
    """A rule about parts of roles as a Lean ``GraphCond``."""
    cases = []
    for case in criterion_lang.alternatives(rule):
        if case["op"] != "some":
            value = criterion_lang.to_lean(case)
            cases.append(f"(Crit.sets ({value} : Crit {arity}))")
            continue
        part, value = case["part"], criterion_lang.to_lean(case["arg"])
        if "empties" in case:
            ends = case["empties"]
            role = criterion_lang.ROLES.index(ends["role"]) - 2
            ends_rule = criterion_lang.to_lean(ends["rule"])
            cases.append(
                f"(GraphCond.someEmptied {part} {value} {role} {ends_rule})"
            )
        else:
            cases.append(f"(GraphCond.somePart {part} {value})")
    text = cases[-1]
    for case_ in reversed(cases[:-1]):
        text = f"(GraphCond.or {case_}\n    {text})"
    return text


def _set_lines(
    term: Term | Nested,
    drops: Drops,
    cancel: dict[str, Any] | None,
    via: Via,
    joint: Via,
) -> list[str]:
    """The definitions of a condition about sets."""
    k = len(term.summed)
    last = criterion_lang.ROLES[k + 2].upper()
    rules = "; ".join(
        f"from {role}: {criterion_lang.render(drop)}"
        for role, drop in zip(sorted(term.summed), drops, strict=True)
    )
    kind, values = _rules_lean(drops, k + 3)
    lines = [
        f"/-- When a variable `{last}` may be removed, {rules}. -/",
        f"def D : {kind} := {values}",
        "",
    ]
    case = None
    if cancel is not None:
        extra, case = _cancel_lines(term, cancel)
        lines += extra
        if not via:
            lines += [
                "/-- After removals by `D`, `C` holds or the treatment "
                "factor cancels. -/",
                f"def H : GraphCond {k + 2} := GraphCond.Pruned",
                f"  (C.sets.or {case}) D",
                "",
            ]
    if via or joint:
        lines += _via_lines(k, via, "", joint, case, drops)
    return lines


def _cancel_lines(
    term: Term | Nested, cancel: dict[str, Any]
) -> tuple[list[str], str]:
    """The definitions of a cancelling factor and its graph condition."""
    k = len(term.summed)
    parts = cancel["parts"]
    m = len(parts)
    if m not in (1, 2) or not all(0 <= i < k for i in parts):
        raise ValueError("one or two summed roles have a shared part")
    if [len(d) for d in cancel["drops"]] != [k + m, k + m] or [
        len(t["drops"]) for t in cancel["then"]
    ] != [k, k]:
        raise ValueError("a cancelling factor needs a rule for every role")
    lines = []

    def define(
        doc: str, name: str, crits: list[dict[str, Any]], arity: int
    ) -> None:
        for crit in crits:
            criterion_lang.check(crit, arity)
        text = "; ".join(criterion_lang.render(c) for c in crits)
        values = ", ".join(criterion_lang.to_lean(c) for c in crits)
        many = name.startswith("D")
        kind = f"Fin {len(crits)} → Crit {arity}" if many else f"Crit {arity}"
        value = f"![{values}]" if many else values
        lines.extend(
            [f"/-- {doc}: {text}. -/", f"def {name} : {kind} := {value}", ""]
        )

    shared = " and ".join(
        f"the part `{criterion_lang.ROLES[k + 2 + i].upper()}` of "
        f"{sorted(term.summed)[role]}"
        for i, role in enumerate(parts)
    )
    define(
        f"T{shared[1:]} {'is' if m == 1 else 'are'} shared",
        "W",
        [cancel["when"]],
        k + 2 + m,
    )
    define(
        "The treatment leaves the outcome factor",
        "L",
        [cancel["leave"]],
        k + 2 + m,
    )
    for i, (name, drops) in enumerate(
        zip(("D₁", "D₂"), cancel["drops"], strict=True)
    ):
        how = "with" if i == 0 else "without"
        define(
            f"A variable leaves the outcome factor {how} the treatment",
            name,
            drops,
            k + 3 + m,
        )
    ends = []
    for i, then in enumerate(cancel["then"]):
        how = "with" if i == 0 else "without"
        if then.get("via"):
            path = f"_E{i + 1}"
            define(
                f"The criterion that remains {how} the treatment",
                f"C{path}",
                [then["criterion"]],
                k + 2,
            )
            define("Its removals", f"D{path}", then["drops"], k + 3)
            lines += _via_lines(k, then["via"], path)
            ends.append(f"H{path}")
            continue
        ends.append(("(E₁.pruned DE₁)", "(E₂.pruned DE₂)")[i])
        define(
            f"The criterion that remains {how} the treatment",
            ("E₁", "E₂")[i],
            [then["criterion"]],
            k + 2,
        )
        define("Its removals", ("DE₁", "DE₂")[i], then["drops"], k + 3)
    step = " ".join(["cancel" if m == 1 else "cancelTwo", *map(str, parts)])
    return lines, f"(GraphCond.{step} W L D₁ D₂\n    {' '.join(ends)})"


def _emptied_lines(name: str, step: dict[str, Any], arity: int) -> list[str]:
    """The criterion by which the variables of a role leave."""
    criterion_lang.check(step["rule"], arity + 1)
    return [
        f"/-- When a variable may leave the role {step['role'].upper()}: "
        f"{criterion_lang.render(step['rule'])}. -/",
        f"def O{name} : Crit {arity + 1} := "
        f"{criterion_lang.to_lean(step['rule'])}",
        "",
    ]


def _joint_lines(k: int, step: dict[str, Any], path: str) -> list[str]:
    """The definitions of the criteria of a joint removal."""
    if len(step["parts"]) != 2:
        raise ValueError("a joint removal has a part of two roles")
    criterion_lang.check_rule(step["when"], k + 4)
    kind, value = f"Crit {k + 4}", ""
    if criterion_lang.has_parts(step["when"]):
        kind, value = f"GraphCond {k + 4}", _rule_lean(step["when"], k + 4)
    return [
        "/-- When parts of two roles may leave together: "
        f"{criterion_lang.render(step['when'])}. -/",
        f"def WJ{path} : {kind} := "
        f"{value or criterion_lang.to_lean(step['when'])}",
        "",
        *_emptied_lines(f"J{path}", step, k + 4),
    ]


def _joint_rule(step: dict[str, Any], path: str) -> tuple[str, str]:
    """The kind of removals with a joint removal, and its last arguments."""
    role = criterion_lang.ROLES.index(step["role"]) - 2
    parts = " ".join(map(str, step["parts"]))
    by = "By" if criterion_lang.has_parts(step["when"]) else ""
    return f"PrunedJoint{by}", f" {parts} WJ{path} {role} OJ{path}"


def _move_lines(k: int, moves: Via, path: str) -> tuple[list[str], list[str]]:
    """The definitions of the criteria of moves, and the moves."""
    lines, terms = [], []
    for i, step in enumerate(moves, 1):
        criterion_lang.check_move(step, k + 2)
        name, one = f"M{path}_{i}", step["take"] == "one"
        role = criterion_lang.ROLES[2 + step["part"]].upper()
        lines += [
            f"/-- When {'a variable' if one else 'a part'} of {role} may "
            f"change its role: {criterion_lang.render(step['when'])}. -/",
            f"def W{name} : Crit {k + 3} := "
            f"{criterion_lang.to_lean(step['when'])}",
            "",
        ]
        ends = []
        for j, end in enumerate(step.get("empties", ()), 1):
            lines += _emptied_lines(f"{name}_{j}", end, k + 3)
            index = criterion_lang.ROLES.index(end["role"]) - 2
            ends.append(f"({index}, O{name}_{j})")
        unions = [[0], [1]] + [
            [criterion_lang.ROLES.index(r) for r in union]
            for union in step["roles"]
        ]
        emptied = "" if one else f"[{', '.join(ends)}] "
        terms.append(
            f"GraphMove.{step['take']} {step['part']} W{name} "
            f"{emptied}!{unions}"
        )
    return lines, terms


def _changes(
    k: int, joint: Via, moves: Via, drops: Drops, path: str
) -> tuple[list[str], str, str]:
    """How the summed roles can change: the definitions, the kind of the
    condition ``H`` and its last arguments."""
    parted = any(map(criterion_lang.has_parts, drops))
    if parted and (joint or moves):
        raise ValueError("a joint removal has rules about whole roles")
    if joint and moves:
        raise ValueError("a condition has a joint removal or moves")
    if joint:
        (step,) = joint
        pruned, end = _joint_rule(step, path)
        return _joint_lines(k, step, path), pruned, end
    if moves:
        lines, terms = _move_lines(k, moves, path)
        return lines, "PrunedMoves", "\n  [" + ",\n   ".join(terms) + "]"
    return [], "PrunedBy" if parted else "Pruned", ""


def _via_lines(
    k: int,
    via: Via,
    path: str,
    joint: Via = (),
    case: str | None = None,
    drops: Drops = (),
    moves: Via = (),
) -> list[str]:
    """The definitions of the steps of a condition and of the condition
    ``H`` with them; ``path`` tells nested conditions apart, and ``case``
    is one more graph condition that may hold."""
    lines, cases = [], [f"C{path}.sets", *([case] if case else [])]
    for i, step in enumerate(via, 1):
        name = f"{path}_{i}"
        then, parts = step["then"], step["parts"]
        count = len(then["drops"])
        arity = k + 2 + len(parts)
        criterion_lang.check(step["when"], arity)
        criterion_lang.check(then["criterion"], count + 2)
        for drop in then["drops"]:
            criterion_lang.check_rule(drop, count + 3)
        unions = [[0], [1]] + [
            [criterion_lang.ROLES.index(r) for r in union]
            for union in step["roles"][:count]
        ]
        rule_type, rules = _rules_lean(then["drops"], count + 3)
        lines += [
            f"/-- A step to {then['shape']}: "
            f"{criterion_lang.render(step['when'])}. -/",
            f"def W{name} : Crit {arity} := "
            f"{criterion_lang.to_lean(step['when'])}",
            "",
            f"/-- Its criterion: {criterion_lang.render(then['criterion'])}. -/",
            f"def C{name} : Crit {count + 2} := "
            f"{criterion_lang.to_lean(then['criterion'])}",
            "",
            "/-- Its removals: "
            + "; ".join(criterion_lang.render(d) for d in then["drops"])
            + ". -/",
            f"def D{name} : {rule_type} := {rules}",
            "",
        ]
        if then.get("via") or then.get("joint") or then.get("moves"):
            lines += _via_lines(
                count,
                then.get("via", ()),
                name,
                then.get("joint", ()),
                drops=then["drops"],
                moves=then.get("moves", ()),
            )
            target = f"H{name}"
        elif any(map(criterion_lang.has_parts, then["drops"])):
            target = f"(GraphCond.PrunedBy C{name}.sets D{name})"
        else:
            target = f"(C{name}.pruned D{name})"
        kind = " ".join([VIA_STEPS[len(parts)], *map(str, parts)])
        if "rule" in step:
            if parts:
                raise ValueError("a step splits or empties a role, not both")
            lines += _emptied_lines(name, step, arity)
            emptied = criterion_lang.ROLES.index(step["role"]) - 2
            kind = f"viaEmptied {emptied} O{name}"
        cases.append(f"(GraphCond.{kind} W{name} !{unions} {target})")
    condition = cases[-1]
    for case in reversed(cases[:-1]):
        condition = f"(GraphCond.or {case}\n    {condition})"
    more, pruned, end = _changes(k, joint, moves, drops, path)
    lines += more
    return [
        *lines,
        "/-- After removals, the criterion or one of the steps holds. -/",
        f"def H{path} : GraphCond {k + 2} := GraphCond.{pruned}",
        f"  {condition} D{path}{end}",
        "",
    ]


def statement_of(term: Term | Nested, direction: str) -> str:
    """The name of the statement of ``direction`` for this kind of shape."""
    prefix = "Formula." if isinstance(term, Nested) else ""
    return prefix + STATEMENTS[direction]


def _set_footer(name: str, direction: str, whole: bool) -> str:
    ns = namespace(name)
    statement = f"IdTheory.Formula.Set{STATEMENTS[direction]}"
    if whole:
        return "\n".join(
            [
                "",
                f"end {ns}",
                "",
                f"example : {statement} {ns}.F {ns}.H :=",
                f"  {ns}.{direction}",
                "",
                f"example : {statement}Mixed {ns}.F {ns}.H :=",
                f"  {statement}.mixed {ns}.{direction}",
                "",
                f"#print axioms {ns}.{direction}",
                "",
            ]
        )
    lines = [
        "",
        f"end {ns}",
        "",
        f"example : {statement} {ns}.F (IdTheory.Crit.pruned {ns}.C {ns}.D) :=",
        f"  {ns}.{direction}",
        "",
        f"example : {statement}Mixed {ns}.F "
        f"(IdTheory.Crit.pruned {ns}.C {ns}.D) :=",
        f"  {statement}.mixed {ns}.{direction}",
        "",
    ]
    if direction == "sufficient":
        lines += [
            f"example : {statement} {ns}.F {ns}.C.sets :=",
            f"  {statement}.of_pruned {ns}.{direction}",
            "",
        ]
    return "\n".join([*lines, f"#print axioms {ns}.{direction}", ""])


def footer(
    name: str,
    direction: str,
    term: Term | Nested | None = None,
    sets: bool = False,
    whole: bool = False,
) -> str:
    """The trusted footer; ``term`` selects the statements for nested
    formulas (a factorization term by default), ``sets`` those for sets of
    variables, and ``whole`` those with the condition ``H``."""
    if sets:
        return _set_footer(name, direction, whole)
    ns = namespace(name)
    statement = (
        STATEMENTS[direction]
        if term is None
        else statement_of(term, direction)
    )
    return "\n".join(
        [
            "",
            f"end {ns}",
            "",
            f"example : IdTheory.{statement} {ns}.F {ns}.C :=",
            f"  {ns}.{direction}",
            "",
            f"example : IdTheory.{statement}Mixed {ns}.F {ns}.C :=",
            f"  IdTheory.{statement}.mixed {ns}.{direction}",
            "",
            f"#print axioms {ns}.{direction}",
            "",
        ]
    )


def scan(body: str) -> list[str]:
    """The banned constructs used in a proof body."""
    text = re.sub(r"--[^\n]*", "", body)
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    words = set(_WORD.findall(text))
    found = [b for b in BANNED if b in words]
    found += [w for w in words if w.startswith("debug.")]
    found += [w for w in words if w.startswith(BANNED_PREFIXES)]
    for option in _OPTION.findall(text):
        if option not in ALLOWED_OPTIONS:
            found.append(f"set_option {option}")
    if re.search(r"^\s*(namespace|end)\s+IdTheory", text, re.MULTILINE):
        found.append("namespace change")
    return sorted(set(found))


def check_imports(imports: Sequence[str]) -> list[str]:
    """Imports outside Mathlib are not allowed."""
    return [m for m in imports if not _IMPORT.match(m)]


@dataclass
class CheckResult:
    """The outcome of checking one proof.

    ``status`` is ``proved``, ``flagged`` (compiles, but uses a flagged
    axiom), ``rejected`` (banned construct or import), or ``failed``
    (does not compile, or the theorem is missing).
    """

    status: str
    axioms: list[str] = field(default_factory=list)
    problems: list[str] = field(default_factory=list)
    log: str = ""

    def to_json(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "axioms": self.axioms,
            "problems": self.problems,
            "log": self.log[-20000:],
        }


def assemble(
    name: str,
    term: Term | Nested,
    crit: dict[str, Any],
    direction: str,
    body: str,
    imports: Sequence[str] = (),
    drops: Drops | None = None,
    cancel: dict[str, Any] | None = None,
    via: Via = (),
    joint: Via = (),
) -> str:
    return (
        header(name, term, crit, imports, drops, cancel, via, joint)
        + body
        + footer(
            name,
            direction,
            term,
            drops is not None,
            cancel is not None or bool(via) or bool(joint),
        )
    )


def _axioms(log: str, theorem: str) -> list[str] | None:
    for match in _AXIOMS.finditer(log):
        if match.group(1) == theorem:
            return [a.strip() for a in match.group(2).split(",") if a.strip()]
    for match in _NO_AXIOMS.finditer(log):
        if match.group(1) == theorem:
            return []
    return None


def check(
    name: str,
    term: Term | Nested,
    crit: dict[str, Any],
    direction: str,
    body: str,
    workdir: Path,
    *,
    imports: Sequence[str] = (),
    drops: Drops | None = None,
    cancel: dict[str, Any] | None = None,
    via: Via = (),
    joint: Via = (),
    lean_path: str | None = None,
    timeout: float = 1800.0,
) -> CheckResult:
    """Check a proof body for ``direction`` in a clean file under
    ``workdir``. ``lean_path`` is ``LEAN_PATH`` with the compiled
    ``IdTheory`` library (default: the environment's)."""
    problems = scan(body) + [f"import {m}" for m in check_imports(imports)]
    if problems:
        return CheckResult("rejected", problems=problems)
    workdir.mkdir(parents=True, exist_ok=True)
    file = workdir / f"Check_{name}_{direction}.lean"
    file.write_text(
        assemble(
            name,
            term,
            crit,
            direction,
            body,
            imports,
            drops,
            cancel,
            via,
            joint,
        )
    )
    env = dict(os.environ)
    if lean_path is not None:
        env["LEAN_PATH"] = lean_path
    try:
        done = subprocess.run(
            ["lean", "-DrelaxedAutoImplicit=false", str(file)],
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return CheckResult("failed", problems=["timeout"])
    log = done.stdout + done.stderr
    theorem = f"{namespace(name)}.{direction}"
    axioms = _axioms(log, theorem)
    if done.returncode != 0 or axioms is None or _ERROR.search(log):
        return CheckResult("failed", problems=["compile"], log=log)
    extra = [a for a in axioms if a not in ALLOWED_AXIOMS]
    if not extra:
        return CheckResult("proved", axioms=axioms, log=log)
    if set(extra) <= FLAGGED_AXIOMS:
        return CheckResult("flagged", axioms=axioms, problems=extra, log=log)
    return CheckResult("rejected", axioms=axioms, problems=extra, log=log)


def main(argv: Sequence[str] | None = None) -> int:
    """``python -m discovery.loop.lean SPEC BODY WORKDIR``: check a proof.

    ``SPEC`` is a JSON file with ``name``, ``term``, ``criterion``,
    ``direction`` and optional ``imports``, ``drops``, ``cancel``,
    ``via`` and ``joint``;
    ``BODY`` is the proof body.
    Prints the result as JSON and exits 0 only for ``proved``.
    """
    import json
    import sys

    args = list(sys.argv[1:] if argv is None else argv)
    spec = json.loads(Path(args[0]).read_text())
    result = check(
        spec["name"],
        shape_from_json(spec["term"]),
        spec["criterion"],
        spec["direction"],
        Path(args[1]).read_text(),
        Path(args[2]),
        imports=spec.get("imports", ()),
        drops=spec.get("drops"),
        cancel=spec.get("cancel"),
        via=spec.get("via", ()),
        joint=spec.get("joint", ()),
    )
    print(json.dumps(result.to_json(), indent=2))
    return 0 if result.status == "proved" else 1


if __name__ == "__main__":
    raise SystemExit(main())
