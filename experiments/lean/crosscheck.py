"""Cross-check the Lean criterion semantics against the Python one.

``gen DIR [--cases N] [--seed S] [--criteria FILE ...]`` writes
``DIR/Cross.lean``, which evaluates ``Crit.Holds`` on random DAGs and
bindings, and ``DIR/expected.json`` with the Python values
(``discovery.loop.criterion_lang.holds``). The criteria are random ones and
those of the given conjecture files. ``compare DIR LOG`` compares the
``#eval`` output in ``LOG`` with the expected values.
"""

from __future__ import annotations

import argparse
import json
import random
import re
import sys
from pathlib import Path
from typing import Any

from discovery.loop.criterion_lang import ROLES, holds, to_lean

NODES = 7
K = 2  # roles beyond t and y


def _roles(rng: random.Random, low: int = 0) -> list[str]:
    roles = list(ROLES[: K + 2])
    return sorted(rng.sample(roles, rng.randint(low, 2)))


def _atom(rng: random.Random) -> dict[str, Any]:
    bar, under = _roles(rng), _roles(rng)
    if rng.random() < 0.25:
        u, v = rng.sample(list(ROLES[: K + 2]), 2)
        return {"op": "anc", "bar": bar, "under": under, "u": u, "v": v}
    x = _roles(rng, 1)
    z = [r for r in _roles(rng, 1) if r not in x] or [
        r for r in ROLES[: K + 2] if r not in x
    ][:1]
    s = [r for r in _roles(rng) if r not in x and r not in z]
    return {
        "op": "dsep",
        "bar": bar,
        "under": under,
        "x": x,
        "z": z,
        "s": s,
    }


def _criterion(rng: random.Random, depth: int = 2) -> dict[str, Any]:
    if depth == 0 or rng.random() < 0.4:
        return _atom(rng)
    op = rng.choice(["and", "or", "not"])
    if op == "not":
        return {"op": "not", "arg": _criterion(rng, depth - 1)}
    return {"op": op, "args": [_criterion(rng, depth - 1) for _ in range(2)]}


def _dag(rng: random.Random) -> dict[str, frozenset[str]]:
    order = list(range(NODES))
    rng.shuffle(order)
    p = rng.choice([0.2, 0.35, 0.5])
    parents: dict[str, set[str]] = {str(v): set() for v in order}
    for i, u in enumerate(order):
        for v in order[i + 1 :]:
            if rng.random() < p:
                parents[str(v)].add(str(u))
    return {v: frozenset(ps) for v, ps in parents.items()}


def _lean_graph(parents: dict[str, frozenset[str]]) -> str:
    rows = [sorted(int(p) for p in parents[str(i)]) for i in range(NODES)]
    return f"mk {json.dumps(rows)}"


def gen(out: Path, cases: int, seed: int, criteria: list[Path]) -> None:
    rng = random.Random(seed)
    fixed = [json.loads(p.read_text())["criterion"] for p in criteria]
    lines = [
        "import IdTheory",
        "open IdTheory Finset",
        "",
        f"def mk (ps : List (List ℕ)) : Graph (Fin {NODES}) := fun i =>",
        "  ((ps.getD i.val []).filterMap fun j =>",
        f"    if h : j < {NODES} then some ⟨j, h⟩ else none).toFinset",
        "",
        f"def bind (l : List ℕ) : Fin {K + 2} → Fin {NODES} := fun i =>",
        f"  ⟨l.getD i.val 0 % {NODES}, Nat.mod_lt _ (by decide)⟩",
        "",
    ]
    expected = []
    for case in range(cases):
        crit = fixed[case % len(fixed)] if fixed and case % 2 else None
        crit = crit or _criterion(rng)
        parents = _dag(rng)
        nodes = rng.sample(range(NODES), K + 2)
        binding = {ROLES[i]: str(v) for i, v in enumerate(nodes)}
        expected.append(holds(crit, parents, binding))
        lines.append(
            f'#eval (s!"case {case} " ++ toString (decide '
            f"(Crit.Holds (k := {K + 2}) ({_lean_graph(parents)}) "
            f"(bind {json.dumps(nodes)}) {to_lean(crit)})))"
        )
    out.mkdir(parents=True, exist_ok=True)
    (out / "Cross.lean").write_text("\n".join(lines) + "\n")
    (out / "expected.json").write_text(json.dumps(expected))


def compare(out: Path, log: Path) -> int:
    expected = json.loads((out / "expected.json").read_text())
    got = {
        int(m.group(1)): m.group(2) == "true"
        for m in re.finditer(r"case (\d+) (true|false)", log.read_text())
    }
    missing = [i for i in range(len(expected)) if i not in got]
    wrong = [i for i, e in enumerate(expected) if i in got and got[i] != e]
    print(
        f"cases {len(expected)}, evaluated {len(got)}, "
        f"true {sum(expected)}, mismatches {len(wrong)}, "
        f"missing {len(missing)}"
    )
    if wrong:
        print("mismatched cases", wrong[:20])
    return 1 if not expected or wrong or missing else 0


def main() -> int:
    parser = argparse.ArgumentParser(prog="crosscheck")
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("gen")
    p.add_argument("out", type=Path)
    p.add_argument("--cases", type=int, default=400)
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--criteria", type=Path, nargs="*", default=[])
    p = sub.add_parser("compare")
    p.add_argument("out", type=Path)
    p.add_argument("log", type=Path)
    args = parser.parse_args()
    if args.command == "gen":
        gen(args.out, args.cases, args.seed, args.criteria)
        return 0
    return compare(args.out, args.log)


if __name__ == "__main__":
    sys.exit(main())
