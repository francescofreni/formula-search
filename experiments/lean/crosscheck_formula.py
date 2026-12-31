"""Cross-check the value of nested formulas in Lean and in Python.

``gen TABLES DIR`` writes ``DIR/Values.lean``, which evaluates the Lean
formula (``IdTheory.Formula.eval`` on rational laws) of every nested shape
of a shapes directory or a prepared scalar library on a random positive law over binary ``T, Y, A,
B`` at every ``(t, y)``, and ``DIR/expected.json`` with the exact Python values
(:func:`exact`, checked against ``id_formulas.numeric`` in floating point). ``compare DIR LOG`` compares Lean's output.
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

from id_formulas.expressions import (
    Expr,
    Prob,
    Product,
    Ratio,
    Sum,
    from_dict,
)
from id_formulas.numeric import Distribution, evaluate

from discovery.loop import lean
from discovery.loop.library import library_records

NODES = ("T", "Y", "A", "B")


def exact(
    expr: Expr, law: dict[tuple[int, ...], Fraction], env: dict[str, int]
) -> Fraction:
    """The value of ``expr`` on a binary law over ``NODES``, as a
    fraction."""

    def prob(variables: frozenset[str]) -> Fraction:
        return sum(
            (
                p
                for x, p in law.items()
                if all(x[NODES.index(v)] == env[v] for v in variables)
            ),
            Fraction(0),
        )

    if isinstance(expr, Prob):
        return prob(expr.target | expr.given) / prob(expr.given)
    if isinstance(expr, Product):
        out = Fraction(1)
        for factor in expr.factors:
            out *= exact(factor, law, env)
        return out
    if isinstance(expr, Sum):
        over = sorted(expr.over)
        return sum(
            (
                exact(expr.body, law, env | dict(zip(over, x, strict=True)))
                for x in itertools.product((0, 1), repeat=len(over))
            ),
            Fraction(0),
        )
    if isinstance(expr, Ratio):
        return exact(expr.numerator, law, env) / exact(
            expr.denominator, law, env
        )
    raise TypeError(f"Unknown expression {expr!r}.")


def gen(tables: Path, out: Path, seed: int) -> None:
    rng = random.Random(seed)
    lines = [
        "import IdTheory",
        f"import {lean.NESTED_MODULE}",
        "open IdTheory Finset",
        "",
        "def law (w : List ℚ) (x : Fin 4 → Fin 2) : ℚ :=",
        "  w.getD ((x 0).val * 8 + (x 1).val * 4 + (x 2).val * 2 + (x 3).val) 0",
        "",
    ]
    expected = {}
    shapes = tables / "shapes.json"
    entries = (
        enumerate(json.loads(shapes.read_text()))
        if shapes.exists()
        else ((int(r["id"][-2:]), r) for r in library_records(tables))
    )
    for i, entry in entries:
        if "type" not in entry["term"]:
            continue
        weights = [rng.randint(1, 9) for _ in range(16)]
        total = sum(weights)
        points = itertools.product((0, 1), repeat=4)
        law = {
            x: Fraction(w, total) for x, w in zip(points, weights, strict=True)
        }
        floats = Distribution(
            NODES,
            {v: (0, 1) for v in NODES},
            {x: float(p) for x, p in law.items()},
        )
        expr = from_dict(entry["term"])
        formula = lean.term_lean(lean.Nested(entry["term"]))
        lines += [f"def F{i} : Formula (Fin 4) := {formula}", ""]
        probabilities = ", ".join(f"{w}/{total}" for w in weights)
        for t, y in itertools.product((0, 1), repeat=2):
            env = {"T": t, "Y": y}
            value = exact(expr, law, env)
            if abs(evaluate(expr, floats, env) - float(value)) > 1e-9:
                raise ValueError(f"shape {i}: the Python evaluators differ")
            expected[f"{i} {t} {y}"] = str(value)
            lines.append(
                f'#eval s!"value {i} {t} {y} '
                f"{{F{i}.eval (V := fun _ => Fin 2) (law [{probabilities}]) "
                f'![{t}, {y}, 0, 0]}}"'
            )
    if not expected:
        raise ValueError("No matching formulas to cross-check")
    out.mkdir(parents=True, exist_ok=True)
    (out / "Values.lean").write_text("\n".join(lines) + "\n")
    (out / "expected.json").write_text(json.dumps(expected, indent=1))


def compare(out: Path, log: Path) -> int:
    expected = json.loads((out / "expected.json").read_text())
    got = dict(
        re.findall(r"value (\d+ \d \d) (-?\d+(?:/\d+)?)", log.read_text())
    )
    wrong = [
        k
        for k, v in expected.items()
        if Fraction(got.get(k, "-1")) != Fraction(v)
    ]
    print(f"values {len(expected)}, evaluated {len(got)}, wrong {len(wrong)}")
    return 1 if not expected or wrong else 0


def main() -> int:
    parser = argparse.ArgumentParser(prog="crosscheck_formula")
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("gen")
    p.add_argument("tables", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--seed", type=int, default=0)
    p = sub.add_parser("compare")
    p.add_argument("out", type=Path)
    p.add_argument("log", type=Path)
    args = parser.parse_args()
    if args.command == "gen":
        gen(args.tables, args.out, args.seed)
        return 0
    return compare(args.out, args.log)


if __name__ == "__main__":
    sys.exit(main())
