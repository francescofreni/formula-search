"""How many valid formulas does the deterministic search prove?

Three sets of formulas are judged by HiProF and given to
``formula_search.lean.find_proof``:

- ``generators``: on the curated tasks and on random tasks, the formulas of
  ID, of ID on equivalent queries, of the templates, of the derivation
  search, and of the library;
- ``discoveries``: the formulas logged by the post-training runs;
- ``one-step``: the 15 formulas of ``experiments/one_step``, on the four
  variants of the four-node DAG.

Run from the repository root::

    python experiments/lean_proofs/coverage.py            # search only
    python experiments/lean_proofs/coverage.py --lean 100 # and check with Lean

``--lean N`` checks at most ``N`` proofs of each set, chosen at random with
a fixed seed, and needs ``PEARL_DOCALCULUS_DIR``.

``--route`` tests one part of the search on every formula. With ``simplify``
the formula as written is not searched, only its simpler forms. With
``versions`` every copy is kept as a version, so no sum moves during the
translation; the formulas without a copy are left out.
"""

from __future__ import annotations

import argparse
import json
import random
import signal
from collections import Counter
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, TypeVar

from hiprof import HPFalsifier

from formula_search.baselines import (
    identify,
    identify_equivalent,
    template_formulas,
)
from formula_search.baselines.library import library_formulas
from formula_search.derivation import derive
from formula_search.docalculus import Query
from formula_search.graph import ADMG
from formula_search.lean import (
    LeanProject,
    Problem,
    UnsupportedFormula,
    check,
    find_proof,
    from_hiprof,
    lean_file,
)
from formula_search.lean.ir import has_versions
from formula_search.suite import CURATED, Task, random_tasks

T = TypeVar("T")
Case = tuple[str, str, str, str]  # graph, treatment, outcome, formula

ONE_STEP_GRAPH = "Z -> X; Z -> Y; X -> M; M -> Y"
ONE_STEP_FORMULAS = [
    "sum_{M,X',Z}{p(X',Z) p(M|X,Z) p(Y|M,X',Z)}",
    "sum_{M,Z}{p(Z) p(M|X,Z) p(Y|M,Z)}",
    "sum_{M,X',Z}{p(Z) p(M|X,Z) p(X'|M) p(Y|M,X',Z)}",
    "sum_{M,X',Z}{p(Z) p(M|X,Z) p(X') p(Y|M,X',Z)}",
    "sum_{M,Z}{p(Z) p(M|X) p(Y|X,M,Z)}",
    "sum_{M,Z,Z'}{p(Z) p(Z') p(M|X,Z') p(Y|X,M,Z)}",
    "sum_{M,X',Z}{p(M|X) p(X') p(Z|X',M) p(Y|X,M,Z)}",
    "sum_{M,X',Z,Z'}{p(X',Z) p(Z'|X') p(M|X,Z') p(Y|X,M,Z)}",
    "sum_{M',X',Z}{p(X') p(M'|X) p(Z|X',M') p(Y|X,Z)}",
    "sum_{Z}{p(Z) p(Y|X,Z)}",
    "sum_{M,X'}{p(M|X) p(X') p(Y|M,X')}",
    "sum_{M,Z}{p(Z) p(M|X) p(Y|M,Z)}",
    "sum_{M,X',Z}{p(X',Z) p(M|X) p(Y|M,X',Z)}",
    "sum_{M,X',Z}{p(Z) p(M|X,Z) p(X') p(Y|M,X')}",
    "sum_{M,Z,Z'}{p(Z) p(Z') p(M|X,Z') p(Y|M,Z)}",
]


class _Timeout(Exception):
    pass


def _alarm(*_: object) -> None:
    raise _Timeout


def limited(seconds: int, function: Callable[[], T]) -> T | None:
    """Return None if the function times out."""
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(seconds)
    try:
        return function()
    except _Timeout:
        return None
    finally:
        signal.alarm(0)


def generated(task: Task) -> list[str]:
    """Return the formulas that the repository's generators give a task."""
    graph, t, y = task.graph, task.treatment, task.outcome
    admg = ADMG.parse(graph)
    identified = identify(graph, t, y)
    formulas = [identified] if identified else []
    if len(admg.nodes) > 9:  # the other generators do not finish
        return formulas
    equivalents = limited(60, lambda: identify_equivalent(graph, t, y))
    formulas += (equivalents or {}).values()
    if len(admg.nodes) <= 6:
        formulas += limited(60, lambda: template_formulas(graph, t, y)) or {}
    bound = 2 if len(admg.nodes) <= 5 else 1
    found = limited(120, lambda: list(derive(graph, t, y, bound))) or []
    formulas += [derivation.formula for derivation in found]
    if not admg.bidirected:
        records = (
            limited(
                90, lambda: library_formulas(admg, task.query, expanded=True)
            )
            or []
        )
        formulas += [record.formula for record in records]
    return formulas


def generators() -> Iterator[Case]:
    tasks = list(CURATED.values())
    for size, seed, bidirected in [(4, 0, False), (5, 1, False), (5, 2, True)]:
        tasks += random_tasks(
            5, size, 0.5, seed, include_bidirected=bidirected
        )
    for task in tasks:
        for formula in generated(task):
            yield task.graph, task.treatment, task.outcome, formula


def discoveries() -> Iterator[Case]:
    logs = Path("experiments/post_training/results").rglob("discoveries.jsonl")
    for log in sorted(logs):
        for line in log.read_text().splitlines():
            if line.strip():
                record = json.loads(line)
                yield (
                    record["graph"],
                    record["treatment"],
                    record["outcome"],
                    record["formula"],
                )


def one_step() -> Iterator[Case]:
    for extra in ["", "; Z -> M", "; X -> Y", "; Z -> M; X -> Y"]:
        for formula in ONE_STEP_FORMULAS:
            yield ONE_STEP_GRAPH + extra, "X", "Y", formula


def judge(case: Case, route: str = "search") -> dict[str, Any] | None:
    """Return HiProF's verdict on a case, and the proof found, if any."""
    graph, treatment, outcome, formula = case
    try:
        expr = from_hiprof(formula, versions=route == "versions")
    except UnsupportedFormula:
        expr = None
    if route == "versions" and (expr is None or not has_versions(expr)):
        return None
    target = f"p({outcome} | do({treatment}))"
    try:
        valid = limited(
            60, lambda: bool(HPFalsifier(graph).check(target, formula))
        )
    except ValueError:
        return None
    if valid is None:
        return None
    row: dict[str, Any] = {"case": case, "valid": valid}
    admg = ADMG.parse(graph)
    query = Query(frozenset({outcome}), frozenset({treatment}))
    if expr is None:
        return row | {"status": "unsupported"}
    proof = find_proof(admg, query, expr, rewrites_only=route == "simplify")
    if proof is None:
        return row | {"status": "no proof"}
    source = lean_file(Problem.of(admg, query, expr), proof)
    return row | {"status": "proof", "lean": source}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--lean", type=int, default=0, metavar="N")
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument(
        "--route",
        choices=["search", "simplify", "versions"],
        default="search",
    )
    args = parser.parse_args()
    project = LeanProject.find() if args.lean else None
    if args.lean and project is None:
        parser.error("--lean needs PEARL_DOCALCULUS_DIR and lake")

    sets = {
        "generators": generators,
        "discoveries": discoveries,
        "one-step": one_step,
    }
    for name, cases in sets.items():
        rows = [
            row
            for case in dict.fromkeys(cases())
            if (row := judge(case, args.route))
        ]
        counts = Counter((row["valid"], row["status"]) for row in rows)
        print(f"{name}: {len(rows)} formulas")
        for (valid, status), count in sorted(counts.items(), reverse=True):
            print(f"  {'valid' if valid else 'invalid'}, {status}: {count}")
        for row in rows:
            if row["valid"] and row["status"] != "proof":
                print(
                    f"  {row['status']}: {row['case'][0]} | {row['case'][3]}"
                )
        if project is not None:
            proved = [row for row in rows if "lean" in row]
            random.Random(0).shuffle(proved)
            proved = proved[: args.lean]
            with ThreadPoolExecutor(args.workers) as pool:
                verdicts = list(
                    pool.map(lambda row: check(row["lean"], project), proved)
                )
            accepted = sum(verdict.accepted for verdict in verdicts)
            print(f"  Lean accepted {accepted} of {len(verdicts)} proofs")
            for row, verdict in zip(proved, verdicts, strict=True):
                if not verdict.accepted:
                    print(f"  rejected: {row['case'][0]} | {row['case'][3]}")


if __name__ == "__main__":
    main()
