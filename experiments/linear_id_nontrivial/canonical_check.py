"""Reduce library-equivalent terms to a canonical form, and check that the
library returns that form.

For every term of an ``exhaustive`` run that is functionally equivalent to
a library formula, two rules are applied until neither applies:

total probability  ``sum_v P(v | C) P(w | v, C) = P(w | C)``, when ``v`` is
                   summed and appears in no other factor;
chain rule         ``P(V | w, C) P(w | C) = P(V, w | C)``.

Both rules hold for every distribution over any finite state spaces, so
the term equals the result, its canonical form, for every state space.
The script then checks whether the canonical form is, up to the normal
form of :meth:`Expr.canonical_key`, one of the formulas that the library
returns on the graph.

Usage, from the repository root::

    python -m experiments.linear_id_nontrivial.canonical_check \
        --runs DIR --library DIR --out DIR --workers 8
"""

from __future__ import annotations

import argparse
import json
import multiprocessing
from collections import Counter
from pathlib import Path
from typing import Any

from id_formulas.admg import ADMG as Mixed
from id_formulas.expressions import Expr, Prob, marginalize, product, render

from discovery.loop.library import library_records
from discovery.terms import Term
from experiments.linear_id_nontrivial.main_test import _load
from linear_id.dictionary import library_terms

NODES = {"four": ["A", "B", "T", "Y"], "three": ["A", "T", "Y"]}

Factor = tuple[frozenset[str], frozenset[str]]


def _expr(summed: set[str], factors: list[Factor]) -> Expr:
    return marginalize(
        sorted(summed),
        product([Prob(target, given) for target, given in factors]),
    )


def _uses(v: str, factors: list[Factor]) -> list[int]:
    return [
        i for i, (target, given) in enumerate(factors) if v in target | given
    ]


def _step(
    summed: set[str], factors: list[Factor]
) -> tuple[str, set[str], list[Factor]] | None:
    """One rewrite, or ``None`` when no rule applies. Total probability
    is tried first."""
    for v in sorted(summed):
        uses = _uses(v, factors)
        if len(uses) != 2:
            continue
        i, j = uses
        for first, second in ((i, j), (j, i)):
            t1, g1 = factors[first]
            t2, g2 = factors[second]
            if t1 == frozenset({v}) and v in g2 and g2 - {v} == g1:
                rest = [f for k, f in enumerate(factors) if k not in (i, j)]
                return "total probability", summed - {v}, rest + [(t2, g1)]
    for i, (t1, g1) in enumerate(factors):
        for j, (t2, g2) in enumerate(factors):
            if i == j or len(t2) != 1:
                continue
            (w,) = t2
            if w in g1 and g1 - {w} == g2:
                rest = [f for k, f in enumerate(factors) if k not in (i, j)]
                return "chain rule", summed, rest + [(t1 | {w}, g2)]
    return None


def canonical(term: Term) -> tuple[Expr, list[dict[str, str]]]:
    """The canonical form of ``term`` and the steps that reach it."""
    summed = set(term.summed)
    factors: list[Factor] = [
        (frozenset({v}), frozenset(c)) for v, c in term.factors
    ]
    steps = []
    while (step := _step(summed, factors)) is not None:
        rule, summed, factors = step
        steps.append({"rule": rule, "result": render(_expr(summed, factors))})
    return _expr(summed, factors), steps


def _graph(row: dict[str, Any], nodes: list[str]) -> Mixed:
    return Mixed(
        nodes,
        [tuple(e) for e in row["directed"]],
        [tuple(e) for e in row["bidirected"]],
    )


def _check(task: tuple[str, dict[str, Any]]) -> dict[str, Any]:
    kind, row = task
    g = _graph(row, NODES[kind])
    library = {f.canonical_key() for f in library_terms(g, "T", "Y")}
    results = []
    for match in row["matches"]:
        form, steps = canonical(Term.from_json(match["term"]))
        results.append(
            {
                "formula": match["formula"],
                "canonical": render(form),
                "steps": steps,
                "returned": form.canonical_key() in library,
            }
        )
    return {"kind": kind, "index": row["index"], "matches": results}


def main() -> None:
    parser = argparse.ArgumentParser(prog="canonical_check")
    parser.add_argument("--runs", type=Path, required=True)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if len(list(library_records(args.library))) != 13:
        raise SystemExit("expected 13 discovered procedures")
    tasks = []
    for kind in NODES:
        for path in sorted((args.runs / kind).glob("shard_*.jsonl")):
            for line in path.read_text().splitlines():
                row = json.loads(line)
                if row["matches"]:
                    tasks.append((kind, row))
    args.out.mkdir(parents=True, exist_ok=True)
    derivations: dict[tuple[str, str], list[dict[str, str]]] = {}
    missing: Counter[tuple[str, str]] = Counter()
    total = 0
    with (
        multiprocessing.Pool(
            args.workers, initializer=_load, initargs=(str(args.library),)
        ) as pool,
        (args.out / "matches.jsonl").open("w") as handle,
    ):
        for record in pool.imap_unordered(_check, tasks, chunksize=8):
            handle.write(json.dumps(record) + "\n")
            for m in record["matches"]:
                total += 1
                key = (m["formula"], m["canonical"])
                derivations.setdefault(key, m["steps"])
                if not m["returned"]:
                    missing[key] += 1
    summary = {
        "graphs": len(tasks),
        "terms": total,
        "not_returned": sum(missing.values()),
        "derivations": [
            {"formula": f, "canonical": c, "steps": s}
            for (f, c), s in sorted(derivations.items())
        ],
        "missing": [
            {"formula": f, "canonical": c, "count": n}
            for (f, c), n in missing.most_common()
        ],
    }
    (args.out / "summary.json").write_text(json.dumps(summary, indent=2))
    print(
        "graphs",
        len(tasks),
        "terms",
        total,
        "derivations",
        len(derivations),
        "canonical form not returned",
        sum(missing.values()),
    )


if __name__ == "__main__":
    main()
