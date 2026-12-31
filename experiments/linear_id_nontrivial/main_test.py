"""Select the gap shapes that relax the graph conditions of the library.

A formula ``F`` of the gap passes when no single library formula is
returned on every graph where ``F`` is valid. Library formulas that are
equal as functions of the observed law count as one, returned wherever one
of them is.

The input is a complete ``exhaustive`` run with all grammars (its records
list every valid formula of a graph, either as equivalent to a library
formula or in a gap class). ``F`` is therefore valid on the graphs where
its class is in the gap and on those where the library returns a formula
equal to it.

The passing shapes are appended to the optional shapes of ``--base`` in
``OUT/shapes.json`` (the earlier tables are linked), sums over a treatment
copy first, then ratios. ``OUT/evidence_XX.json`` lists graphs on which
the shape is in the gap, and ``OUT/main_test.json`` the counts.

Usage, from the repository root::

    python -m experiments.linear_id_nontrivial.main_test --run DIR \\
        --library DIR --base DIR --out DIR
"""

from __future__ import annotations

import argparse
import json
import os
from collections import defaultdict
from collections.abc import Iterable, Mapping, Set
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any, TypeVar

from id_formulas.admg import ADMG
from id_formulas.discovered import register
from id_formulas.expressions import (
    Expr,
    normalize,
    rename,
    render,
)

from discovery.dag import Dag
from discovery.loop.library import library_records, procedure
from discovery.terms import formula, shape_of
from experiments.linear_id_nontrivial.__main__ import _fingerprint
from linear_id import DiscreteModel
from linear_id.dictionary import library_terms

NODES = ("A", "B", "T", "Y")
EVIDENCE = 12
Print = tuple[int, ...]
Key = TypeVar("Key")


def complete_model() -> DiscreteModel:
    """The model of a complete DAG over ``NODES``, whose observed law is
    unconstrained, so equal fingerprints mean equal functions (with high
    probability)."""
    edges = [(a, b) for i, a in enumerate(NODES) for b in NODES[i + 1 :]]
    return DiscreteModel(Dag.build(list(NODES), edges))


def uncovered(
    valid: Mapping[Key, Set[int]], returned: Iterable[Set[int]]
) -> list[Key]:
    """The formulas whose graphs no single set of ``returned`` contains."""
    sets = list(returned)
    return [
        f for f, graphs in valid.items() if not any(graphs <= r for r in sets)
    ]


def graph_of(record: Mapping[str, Any]) -> ADMG:
    return ADMG(
        list(NODES),
        [tuple(e) for e in record["directed"]],
        [tuple(e) for e in record["bidirected"]],
    )


def _load(library: str | None) -> None:
    # One registry per process, containing only the experiment’s selected additions.
    if library is not None:
        for record in library_records(library):
            register(procedure(record))


def _returned(record: dict[str, Any]) -> tuple[int, list[Print]]:
    model = complete_model()
    terms = library_terms(graph_of(record), "T", "Y")
    return record["index"], sorted({_fingerprint(model, t) for t in terms})


def _read(run: Path) -> dict[int, dict[str, Any]]:
    records: dict[int, dict[str, Any]] = {}
    for path in sorted(run.glob("shard_*.jsonl")):
        with path.open() as handle:
            for line in handle:
                record = json.loads(line)
                record.pop("matches")
                index = record["index"]
                if index in records:
                    raise ValueError(f"Duplicate graph {index} in {path}")
                records[index] = record
    if not records:
        raise ValueError(f"No graph records in {run}")
    return records


def _role_form(expr: Expr) -> tuple[str, Expr, dict[str, str]]:
    """The shape text, the formula over the roles, and ``role -> variable``."""
    text, binding = shape_of(expr)
    roles = normalize(rename(expr, {v: r for r, v in binding.items()}))
    if render(roles) != text:
        raise ValueError(f"{text} is not the rendering of its formula.")
    return text, roles, binding


def _evidence(
    records: list[tuple[dict[str, Any], dict[str, str]]],
) -> list[dict[str, Any]]:
    """Up to ``EVIDENCE`` of the graphs, evenly spaced, with the summed
    variables renamed to roles."""
    step = max(1, len(records) // EVIDENCE)
    out = []
    for record, binding in records[::step][:EVIDENCE]:
        name = {v: r for r, v in binding.items()}
        out.append(
            {
                "nodes": ["T", "Y", *sorted(binding)],
                "edges": [
                    [name.get(a, a), name.get(b, b)]
                    for a, b in record["directed"]
                ],
                "bidirected": [
                    [name.get(a, a), name.get(b, b)]
                    for a, b in record["bidirected"]
                ],
                "valid": True,
            }
        )
    return out


def select(run: Path, library: Path | None) -> list[dict[str, Any]]:
    """The passing shapes with their formula, counts and evidence."""
    records = _read(run)
    with ProcessPoolExecutor(
        max_workers=os.cpu_count(),
        initializer=_load,
        initargs=(str(library) if library else None,),
    ) as pool:
        result = list(pool.map(_returned, records.values(), chunksize=40))
    returned: dict[Print, set[int]] = defaultdict(set)
    for index, found in result:
        for p in found:
            returned[p].add(index)
    model = complete_model()
    terms: dict[str, Expr] = {}
    gap: dict[str, set[int]] = defaultdict(set)
    for index, record in records.items():
        for text, data in zip(
            record["representatives"],
            record["representative_terms"],
            strict=True,
        ):
            terms.setdefault(text, formula(data))
            gap[text].add(index)
    prints = {f: _fingerprint(model, e) for f, e in terms.items()}
    valid = {f: gap[f] | returned.get(prints[f], set()) for f in terms}
    entries: dict[str, dict[str, Any]] = {}
    for f in uncovered(valid, returned.values()):
        text, roles, binding = _role_form(terms[f])
        entry = entries.setdefault(
            text,
            {
                "shape": text,
                "term": roles.to_dict(),
                "formulas": [],
                "gap_graphs": 0,
                "_records": [],
            },
        )
        best = max(returned.values(), key=lambda r: len(r & valid[f]))
        entry["formulas"].append(
            {
                "formula": f,
                "valid": len(valid[f]),
                "in_gap": len(gap[f]),
                "returned": len(returned.get(prints[f], set())),
                "largest_overlap": len(best & valid[f]),
            }
        )
        entry["gap_graphs"] += len(gap[f])
        entry["_records"] += [(records[i], binding) for i in sorted(gap[f])]
    for entry in entries.values():
        entry["evidence"] = _evidence(entry.pop("_records"))
    return sorted(
        entries.values(), key=lambda e: ("ratio" in str(e["term"]), e["shape"])
    )


def main() -> None:
    parser = argparse.ArgumentParser(prog="main_test")
    parser.add_argument("--run", type=Path, required=True)
    parser.add_argument("--library", type=Path)
    parser.add_argument("--base", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    shapes = []
    if args.base:
        shapes = json.loads((args.base / "shapes.json").read_text())
        for path in sorted(args.base.glob("table_*.json")):
            link = args.out / path.name
            if not link.exists():
                link.symlink_to(path.resolve())
    counts = []
    for entry in select(args.run, args.library):
        index = len(shapes)
        evidence = entry.pop("evidence")
        (args.out / f"evidence_{index:02d}.json").write_text(
            json.dumps(evidence, indent=1) + "\n"
        )
        counts.append({"index": index, **entry})
        shapes.append(
            {
                "shape": entry["shape"],
                "term": entry["term"],
                "graphs": ["four variables"],
                "terms": entry["gap_graphs"],
            }
        )
        print(index, entry["shape"], entry["formulas"], flush=True)
    (args.out / "shapes.json").write_text(json.dumps(shapes, indent=2) + "\n")
    (args.out / "main_test.json").write_text(
        json.dumps(counts, indent=2) + "\n"
    )


if __name__ == "__main__":
    main()
