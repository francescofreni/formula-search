"""Cross-check formulas and conditions with sets of variables in Lean and
in Python.

``gen EXACT DIR`` reads the ``exact_*.json`` files of ``EXACT`` and writes
``DIR/Sets.lean``, which evaluates, for every shape and split of the summed
variables,

* the Lean formula (``IdTheory.SetFormula.eval`` of ``Formula.bindSets``)
  on a random positive law at every ``(t, y)``;
* the criterion ``C``, for one removed variable the removal criteria ``D``,
  and the criteria of a cancelling factor and of the steps
  (``IdTheory.Crit.HoldsSets``) on random DAGs with two hidden variables,
* every criterion inside the steps, and every rule about some part of a role
  (``IdTheory.GraphCond.somePart``), for random disjoint sets,

and ``DIR/expected.json`` with the values in Python. ``compare DIR LOG``
compares Lean's output with them.
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

from discovery.loop import criterion_lang, lean
from discovery.terms import formula
from experiments.lean import crosscheck_formula
from experiments.linear_id_nontrivial.set_check import bind_sets, members

SPLITS = ((2, 1), (1, 2), (0, 2), (2, 0))
HIDDEN = ("U1", "U2")


def _finset(indices: list[int]) -> str:
    return "{" + ", ".join(map(str, indices)) + "}" if indices else "∅"


def _binding(
    sets: dict[str, tuple[str, ...]], nodes: tuple[str, ...], roles: list[str]
) -> str:
    bound = [
        _finset([nodes.index(v) for v in sets.get(r, (r,))]) for r in roles
    ]
    return "![" + ", ".join(bound) + "]"


def _law(size: int, rng: random.Random) -> tuple[list[int], int]:
    weights = [rng.randint(1, 9) for _ in range(2**size)]
    return weights, sum(weights)


def _random_dag(
    nodes: tuple[str, ...], rng: random.Random
) -> dict[str, frozenset[str]]:
    order = list(nodes)
    rng.shuffle(order)
    order.sort(key=lambda v: v not in HIDDEN)
    p = rng.choice((0.2, 0.35, 0.5))
    return {
        v: frozenset(u for u in order[:i] if rng.random() < p)
        for i, v in enumerate(order)
    }


def _values(
    data: dict[str, Any],
    sets: dict[str, tuple[str, ...]],
    tag: str,
    rng: random.Random,
) -> tuple[list[str], dict[str, str]]:
    roles = ["T", "Y", *sorted(sets)]
    nodes = ("T", "Y", *(v for r in sorted(sets) for v in sets[r]))
    n = len(nodes)
    weights, total = _law(n, rng)
    law = {
        x: Fraction(w, total)
        for x, w in zip(
            itertools.product((0, 1), repeat=n), weights, strict=True
        )
    }
    expr = bind_sets(formula(data["term"]), sets)
    name = data["name"]
    binding = _binding(sets, nodes, roles)
    index = " + ".join(f"(x {i}).val * {2 ** (n - 1 - i)}" for i in range(n))
    lines = [
        f"def law{tag} (x : Fin {n} → Fin 2) : ℚ :=",
        f"  ([{', '.join(map(str, weights))}] : List ℚ).getD ({index}) 0"
        f" / {total}",
    ]
    expected = {}
    old = crosscheck_formula.NODES
    crosscheck_formula.NODES = nodes  # type: ignore[assignment]
    try:
        for t, y in itertools.product((0, 1), repeat=2):
            key = f"value {tag} {t} {y}"
            expected[key] = str(
                crosscheck_formula.exact(expr, law, {"T": t, "Y": y})
            )
            point = ", ".join([str(t), str(y), *["0"] * (n - 2)])
            lines.append(
                f'#eval s!"{key} {{(F{name}.bindSets (κ := Fin {n}) '
                f"{binding}).eval (V := fun _ => Fin 2) law{tag} "
                f'![{point}]}}"'
            )
    finally:
        crosscheck_formula.NODES = old
    return lines, expected


Check = tuple[
    str, dict[str, Any], dict[str, tuple[str, ...]], dict[str, tuple[str, ...]]
]


def _binding_of(
    sets: dict[str, tuple[str, ...]], base: dict[str, tuple[str, ...]]
) -> dict[str, tuple[str, ...]]:
    """The binding of the criterion language: the roles ``~``, ``~~``, ...
    after the summed ones are the further roles in order."""
    rest = {r: base[r] for r in ("t", "y")}
    names = zip(criterion_lang.ROLES[2:], sorted(sets), strict=False)
    return {**rest, **{role: sets[name] for role, name in names}}


def _with_parts(
    sets: dict[str, tuple[str, ...]], parts: list[int], size: int
) -> dict[str, tuple[str, ...]]:
    """The first ``size`` variables of each given role as further roles."""
    roles = sorted(sets)
    out = dict(sets)
    for i, index in enumerate(parts, 1):
        role = roles[index]
        out["~" * i] = out[role][:size]
        out[role] = out[role][size:]
    return out


def _rule_checks(
    label: str,
    rules: list[dict[str, Any]],
    sets: dict[str, tuple[str, ...]],
    base: dict[str, tuple[str, ...]],
) -> list[Check]:
    """The removal criteria for the first variable of every role."""
    checks: list[Check] = []
    for j, role in enumerate(sorted(sets)):
        for v in sets[role][:1]:
            full = {**sets, role: sets[role][1:], "~~~": (v,)}
            bound = _binding_of(full, base)
            checks.append((f"{label} {j}", rules[j], full, bound))
    return checks


def _cancel_checks(
    name: str,
    cancel: dict[str, Any],
    sets: dict[str, tuple[str, ...]],
    base: dict[str, tuple[str, ...]],
) -> list[Check]:
    """The criteria of a cancelling factor."""
    checks: list[Check] = []
    for i, then in enumerate(cancel["then"]):
        checks.append((f"E{i}_{name}", then["criterion"], dict(sets), base))
        checks += _rule_checks(f"DE{i}_{name}", then["drops"], sets, base)
    for size in range(3):
        kept = _with_parts(sets, cancel["parts"], size)
        bound = _binding_of(kept, base)
        checks.append((f"W{name}", cancel["when"], kept, bound))
        checks.append((f"L{name}", cancel["leave"], kept, bound))
        for i, rules in enumerate(cancel["drops"]):
            checks += _rule_checks(f"R{i}_{name}", rules, kept, base)
    return checks


def _emptied_checks(
    label: str,
    step: dict[str, Any],
    kept: dict[str, tuple[str, ...]],
    base: dict[str, tuple[str, ...]],
) -> list[Check]:
    """The rule for the first variable of the role that is emptied."""
    if "rule" not in step:
        return []
    role = sorted(kept)[criterion_lang.ROLES.index(step["role"]) - 2]
    rest = {**kept, role: kept[role][1:]}
    full = {**rest, "~~~": kept[role][:1]}
    if not kept[role]:
        return []
    return [(label, step["rule"], full, _binding_of(full, base))]


def _conditions(
    data: dict[str, Any],
    sets: dict[str, tuple[str, ...]],
    tag: str,
    rng: random.Random,
    count: int,
) -> tuple[list[str], dict[str, str]]:
    roles = sorted(sets)
    nodes = ("T", "Y", *(v for r in roles for v in sets[r]), *HIDDEN)
    n = len(nodes)
    name = data["name"]
    lines, expected = [], {}
    for g in range(count):
        parents = _random_dag(nodes, rng)
        graph = ", ".join(
            _finset(sorted(nodes.index(p) for p in parents[v])) for v in nodes
        )
        lines.append(f"def g{tag}_{g} : Graph (Fin {n}) := ![{graph}]")
        base: dict[str, tuple[str, ...]] = {"t": ("T",), "y": ("Y",)}
        base |= {r.lower(): sets[r] for r in roles}
        checks = [(f"C{name}", data["criterion"], dict(sets), base)]
        for i, role in enumerate(roles):
            for v in sets[role][:1]:
                rest = {**sets, role: tuple(u for u in sets[role] if u != v)}
                last = criterion_lang.ROLES[2 + len(roles)]
                bound = {**base, role.lower(): rest[role], last: (v,)}
                full = {**rest, "~": (v,)}
                checks.append((f"D{name} {i}", data["drops"][i], full, bound))
        if "cancel" in data:
            checks += _cancel_checks(name, data["cancel"], sets, base)
        for i, step in enumerate(data.get("via", [])):
            for size in range(3):
                kept = _with_parts(sets, step["parts"], size)
                bound = _binding_of(kept, base)
                checks.append((f"V{i}_{name}", step["when"], kept, bound))
                checks += _emptied_checks(f"O{i}_{name}", step, kept, base)
        for i, step in enumerate(data.get("joint", [])):
            for size in range(3):
                kept = _with_parts(sets, step["parts"], size)
                bound = _binding_of(kept, base)
                checks.append((f"J{i}_{name}", step["when"], kept, bound))
                checks += _emptied_checks(f"OJ{i}_{name}", step, kept, base)
        for j, (crit, spec, lean_sets, bound) in enumerate(checks):
            key = f"holds {tag} {g} {j}"
            expected[key] = str(
                criterion_lang.holds_sets(spec, parents, bound)
            ).lower()
            order = ["T", "Y", *sorted(lean_sets)]
            lines.append(
                f'#eval s!"{key} {{decide (Crit.HoldsSets g{tag}_{g} '
                f'{_binding(lean_sets, nodes, order)} ({crit}))}}"'
            )
    return lines, expected


def _step_lines(data: dict[str, Any], k: int) -> list[str]:
    """The Lean definitions of the criteria of the steps."""
    lines = []
    for i, step in enumerate(data.get("via", [])):
        lines.append(
            f"def V{i}_{data['name']} : "
            f"Crit {k + 2 + len(step['parts'])} := "
            f"{criterion_lang.to_lean(step['when'])}"
        )
    for label, kind in (("", "via"), ("J", "joint")):
        for i, step in enumerate(data.get(kind, [])):
            arity = k + 2 + len(step["parts"])
            if kind == "joint":
                lines.append(
                    f"def J{i}_{data['name']} : Crit {arity} := "
                    f"{criterion_lang.to_lean(step['when'])}"
                )
            if "rule" in step:
                lines.append(
                    f"def O{label}{i}_{data['name']} : Crit {arity + 1} "
                    f":= {criterion_lang.to_lean(step['rule'])}"
                )
    return lines


Inner = list[tuple[str, dict[str, Any], int]]


def _plain(rule: dict[str, Any]) -> dict[str, Any]:
    """A rule without its alternatives about parts of roles."""
    if not criterion_lang.has_parts(rule):
        return rule
    cases = [c for c in criterion_lang.alternatives(rule) if c["op"] != "some"]
    return {"op": "or", "args": cases} if cases else {"op": "false"}


def _part_rules(rule: dict[str, Any], size: int) -> Inner:
    """The alternatives about parts of roles in a rule with ``size`` roles
    besides the removed variable, and the criteria inside them."""
    found: Inner = []
    for case in criterion_lang.alternatives(rule):
        if case["op"] != "some":
            continue
        arg = criterion_lang.to_lean(case["arg"])
        found.append((arg, case["arg"], size + 2))
        if "empties" in case:
            ends = case["empties"]["rule"]
            found.append((criterion_lang.to_lean(ends), ends, size + 3))
        else:
            found.append((f"some {case['part']} {arg}", case, size + 1))
    return found


def _inner(data: dict[str, Any], k: int) -> Inner:
    """The Lean text, the rule and the number of roles of every criterion
    and rule of the steps of a condition with ``k`` roles."""
    found: Inner = []
    for step in data.get("via", []):
        then = step["then"]
        size = 2 + len(then["drops"])
        plain = [
            (step["when"], k + len(step["parts"])),
            (then["criterion"], size),
            *((_plain(rule), size + 1) for rule in then["drops"]),
        ]
        found += [(criterion_lang.to_lean(c), c, n) for c, n in plain]
        for rule in then["drops"]:
            found += _part_rules(rule, size)
        for move in then.get("moves", []):
            rules = [(move["when"], size + 1)]
            rules += [(e["rule"], size + 2) for e in move.get("empties", [])]
            found += [(criterion_lang.to_lean(c), c, n) for c, n in rules]
        found += _inner(then, size)
    return found


def _step_conditions(
    inner: Inner, tag: str, rng: random.Random, count: int
) -> tuple[list[str], dict[str, str]]:
    """The criteria inside the steps on random DAGs and disjoint sets."""
    nodes = ("T", "Y", "A1", "A2", "B1", "B2", "C1", *HIDDEN)
    n = len(nodes)
    lines, expected = [], {}
    for g in range(count if inner else 0):
        parents = _random_dag(nodes, rng)
        graph = ", ".join(
            _finset(sorted(nodes.index(p) for p in parents[v])) for v in nodes
        )
        lines.append(f"def s{tag}_{g} : Graph (Fin {n}) := ![{graph}]")
        for j, (text, rule, size) in enumerate(inner):
            roles = criterion_lang.ROLES[2:size]
            sets: dict[str, tuple[str, ...]] = {r: () for r in roles}
            for v in nodes[2:-2]:
                role = rng.choice(("", *roles))
                if role:
                    sets[role] = (*sets[role], v)
            bound = {"t": ("T",), "y": ("Y",), **sets}
            key = f"holds {tag} {g} {j}"
            expected[key] = str(
                criterion_lang.holds_sets(rule, parents, bound)
            ).lower()
            binding = _binding(bound, nodes, list(bound))
            some, part, arg = text.partition("some ")
            claim = (
                f"GraphCond.somePart {arg.replace(' ', ' (', 1)}) {n} "
                f"s{tag}_{g} {binding}"
                if part and not some
                else f"Crit.HoldsSets s{tag}_{g} {binding} ({text})"
            )
            lines.append(f'#eval s!"{key} {{decide ({claim})}}"')
    return lines, expected


def _cancel_lines(data: dict[str, Any], k: int) -> list[str]:
    lines: list[str] = []
    if "cancel" in data:
        cancel = data["cancel"]
        m = len(cancel["parts"])
        for label, crit in (("W", "when"), ("L", "leave")):
            lines.append(
                f"def {label}{data['name']} : Crit {k + 2 + m} := "
                f"{criterion_lang.to_lean(cancel[crit])}"
            )
        for i, rules in enumerate(cancel["drops"]):
            values = ", ".join(criterion_lang.to_lean(d) for d in rules)
            lines.append(
                f"def R{i}_{data['name']} : "
                f"Fin {k + m} → Crit {k + 3 + m} := ![{values}]"
            )
        for i, then in enumerate(cancel["then"]):
            values = ", ".join(
                criterion_lang.to_lean(d) for d in then["drops"]
            )
            lines += [
                f"def E{i}_{data['name']} : Crit {k + 2} := "
                f"{criterion_lang.to_lean(then['criterion'])}",
                f"def DE{i}_{data['name']} : "
                f"Fin {k} → Crit {k + 3} := ![{values}]",
            ]
    return lines


def gen(exact: Path, out: Path, seed: int, count: int) -> None:
    rng = random.Random(seed)
    lines = [
        "import IdTheory",
        f"import {lean.NESTED_MODULE}",
        f"import {lean.SET_MODULE}",
        f"import {lean.PART_MODULE}",
        "open IdTheory Finset",
        "",
        "instance {k n : ℕ} (i : Fin k) (W : Crit (k + 1 + 2))",
        "    (G : Graph (Fin n)) (R : Fin (k + 2) → Finset (Fin n)) :",
        "    Decidable (GraphCond.somePart i W n G R) := by",
        "  unfold GraphCond.somePart; infer_instance",
        "",
    ]
    expected: dict[str, str] = {}
    for path in sorted(exact.glob("exact_*.json")):
        data = json.loads(path.read_text())
        data["name"] = path.stem.removeprefix("exact_")
        term = lean.shape_from_json(data["term"])
        k = len(data["drops"])
        inner = [x for d in data["drops"] for x in _part_rules(d, k + 2)]
        inner += _inner(data, k + 2)
        for step in data.get("joint", []):
            inner += _part_rules(step["when"], k + 3)
            step["when"] = _plain(step["when"])
        data["drops"] = [_plain(d) for d in data["drops"]]
        drops = ", ".join(criterion_lang.to_lean(d) for d in data["drops"])
        lines += [
            f"def F{data['name']} : Formula (Fin {k + 2}) := "
            f"{lean.term_lean(lean.as_nested(term))}",
            f"def C{data['name']} : Crit {k + 2} := "
            f"{criterion_lang.to_lean(data['criterion'])}",
            f"def D{data['name']} : Fin {k} → Crit {k + 3} := ![{drops}]",
        ]
        lines += _cancel_lines(data, k)
        lines += _step_lines(data, k)
        for a, b in SPLITS if k == 2 else ((2, 0), (3, 0)):
            sets = members((a, b))
            if k == 1:
                sets = {"A": sets["A"]}
            tag = f"{data['name']}_{a}{b}"
            for part in (
                _values(data, sets, tag, rng),
                _conditions(data, sets, tag, rng, count),
            ):
                lines += part[0]
                expected |= part[1]
        steps = _step_conditions(inner, f"{data['name']}_steps", rng, count)
        lines += steps[0]
        expected |= steps[1]
    if not expected:
        raise ValueError("No matching formulas to cross-check")
    out.mkdir(parents=True, exist_ok=True)
    (out / "Sets.lean").write_text("\n".join(lines) + "\n")
    (out / "expected.json").write_text(json.dumps(expected, indent=1))


def compare(out: Path, log: Path) -> int:
    expected = json.loads((out / "expected.json").read_text())
    text = log.read_text()
    got = dict(re.findall(r"(value \S+ \d \d) (-?\d+(?:/\d+)?)", text))
    got |= dict(re.findall(r"(holds \S+ \d+ \d+) (true|false)", text))
    wrong = [
        k
        for k, v in expected.items()
        if k not in got
        or (
            Fraction(got[k]) != Fraction(v)
            if k.startswith("value")
            else got[k] != v
        )
    ]
    holds = [v for k, v in expected.items() if k.startswith("holds")]
    print(
        f"expected {len(expected)} ({len(expected) - len(holds)} values, "
        f"{len(holds)} conditions, {holds.count('true')} of them true), "
        f"evaluated {len(got)}, wrong {len(wrong)} {wrong[:5]}"
    )
    return 1 if not expected or wrong else 0


def main() -> int:
    parser = argparse.ArgumentParser(prog="crosscheck_sets")
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("gen")
    p.add_argument("exact", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--graphs", type=int, default=12)
    p = sub.add_parser("compare")
    p.add_argument("out", type=Path)
    p.add_argument("log", type=Path)
    args = parser.parse_args()
    if args.command == "gen":
        gen(args.exact, args.out, args.seed, args.graphs)
        return 0
    return compare(args.out, args.log)


if __name__ == "__main__":
    sys.exit(main())
