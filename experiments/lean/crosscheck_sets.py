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
from experiments.lean import crosscheck_formula
from experiments.linear_id_nontrivial.set_check import bind_sets, members
from experiments.linear_id_nontrivial.terms import formula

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


def gen(exact: Path, out: Path, seed: int, count: int) -> None:
    rng = random.Random(seed)
    lines = [
        "import IdTheory",
        f"import {lean.NESTED_MODULE}",
        f"import {lean.SET_MODULE}",
        "open IdTheory Finset",
        "",
    ]
    expected: dict[str, str] = {}
    for path in sorted(exact.glob("exact_*.json")):
        data = json.loads(path.read_text())
        data["name"] = path.stem.removeprefix("exact_")
        term = lean.shape_from_json(data["term"])
        k = len(data["drops"])
        drops = ", ".join(criterion_lang.to_lean(d) for d in data["drops"])
        lines += [
            f"def F{data['name']} : Formula (Fin {k + 2}) := "
            f"{lean.term_lean(lean.as_nested(term))}",
            f"def C{data['name']} : Crit {k + 2} := "
            f"{criterion_lang.to_lean(data['criterion'])}",
            f"def D{data['name']} : Fin {k} → Crit {k + 3} := ![{drops}]",
        ]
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
    return 1 if wrong else 0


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
