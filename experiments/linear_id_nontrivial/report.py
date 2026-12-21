"""Collect the non-triviality results, criteria and Lean status.

Writes ``nontrivial.json`` and ``report.md``. Inputs: the candidate and
truth-table directory, the separation directory, the criterion directory,
and a JSON file mapping shape index to its Lean status.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path
from typing import Any

from experiments.linear_id_nontrivial.criteria import describe, route
from experiments.linear_id_nontrivial.lean_export import _maximal_valid
from experiments.linear_id_nontrivial.terms import Term
from linear_id.admg import ADMG

KINDS = ("chain", "random0", "random1", "random2")


def _load(path: Path) -> Any:
    return json.loads(path.read_text())


def _shape_record(
    index: int, table: dict[str, Any], crit: dict[str, Any] | None
) -> dict[str, Any]:
    term = Term.from_json(table["term"])
    nodes = table["nodes"]
    maximal = _maximal_valid(table)
    derivations: dict[str, Any] = {}
    for key in maximal:
        graph = ADMG.from_key(nodes, key)
        found = route(term, graph)
        derivations[key] = None if found is None else describe(term, found)
    return {
        "index": index,
        "shape": table["shape"],
        "nodes": nodes,
        "valid": table["valid"],
        "graphs": table["graphs"],
        "minimal_invalid": table["minimal_invalid"],
        "maximal_valid": maximal,
        "derivations": derivations,
        "criterion": (
            None
            if crit is None
            else {
                "route": crit["route"],
                "false_positive": len(crit["false_positive"]),
                "false_negative": len(crit["false_negative"]),
            }
        ),
    }


def collect(
    tables: Path, separation: Path, criteria: Path, lean: dict[str, str]
) -> dict[str, Any]:
    listed = _load(tables / "shapes.json")
    index = {e["shape"]: i for i, e in enumerate(listed)}
    graphs: dict[str, Any] = {}
    shapes_used: set[int] = set()
    for kind in KINDS:
        path = separation / f"separation_{kind}.json"
        if not path.exists():
            graphs[kind] = None
            continue
        classes = _load(path)["classes"]
        total = len(_load(tables / f"candidates_{kind}.json")["classes"])
        nontrivial = [c for c in classes if c["status"] == "non-trivial"]
        shapes_used |= {index[c["shape"]] for c in nontrivial}
        graphs[kind] = {
            "classes": total,
            "decided": len(classes),
            "status": dict(Counter(c["status"] for c in classes)),
            "nontrivial": [
                {
                    "formula": c["formula"],
                    "shape": index[c["shape"]],
                    "binding": c["binding"],
                    "pool": c["pool"],
                    "separators": c["separators"],
                }
                for c in nontrivial
            ],
            "trivial": [
                {
                    "formula": c["formula"],
                    "shape": index[c["shape"]],
                    "contained_in": c["contained_in"],
                }
                for c in classes
                if c["status"] == "trivial"
            ],
            "undecided": [
                {"formula": c["formula"], "undecided": c["undecided"]}
                for c in classes
                if c["status"] == "undecided"
            ],
        }
    shapes: dict[str, Any] = {}
    for i in sorted(shapes_used):
        crit_path = criteria / f"criterion_{i:02d}.json"
        crit = _load(crit_path) if crit_path.exists() else None
        record = _shape_record(i, _load(tables / f"table_{i:02d}.json"), crit)
        record["lean"] = lean.get(str(i), "not built")
        shapes[str(i)] = record
    all_criteria: dict[str, Any] = {}
    for path in sorted(criteria.glob("criterion_*.json")):
        crit = _load(path)
        all_criteria[path.stem.removeprefix("criterion_")] = {
            "shape": crit["shape"],
            "valid": crit["valid"],
            "route": crit["route"],
            "false_positive": len(crit["false_positive"]),
            "false_negative": len(crit["false_negative"]),
        }
    return {
        "graphs": graphs,
        "shapes": shapes,
        "criteria": all_criteria,
        "lean": lean,
    }


def _markdown(data: dict[str, Any]) -> str:
    out = ["# Non-trivial formulas: criteria and Lean status", ""]
    out += [
        "## Non-triviality",
        "",
        "| graph | classes | decided | non-trivial | trivial | undecided |",
        "|---|---|---|---|---|---|",
    ]
    for kind, g in data["graphs"].items():
        if g is None:
            out.append(f"| {kind} | – | missing | | | |")
            continue
        s = g["status"]
        out.append(
            f"| {kind} | {g['classes']} | {g['decided']} | "
            f"{s.get('non-trivial', 0)} | {s.get('trivial', 0)} | "
            f"{s.get('undecided', 0)} |"
        )
    out += [
        "",
        "## Criterion versus truth tables (all ADMGs)",
        "",
        "| shape | formula | valid | route | false + | false − | Lean |",
        "|---|---|---|---|---|---|---|",
    ]
    for i, c in data["criteria"].items():
        lean = data["lean"].get(str(int(i)), "not built")
        out.append(
            f"| {int(i)} | {c['shape']} | {c['valid']} | {c['route']} | "
            f"{c['false_positive']} | {c['false_negative']} | {lean} |"
        )
    for i, s in data["shapes"].items():
        out += [
            "",
            f"## Shape {i}: {s['shape']}",
            "",
            f"Valid on {s['valid']} of {s['graphs']} ADMGs over "
            f"{', '.join(s['nodes'])}. Lean: {s['lean']}.",
            "",
            f"Necessary and sufficient: the ADMG contains none of these "
            f"{len(s['minimal_invalid'])} minimal invalid ADMGs (directed "
            "edges `a>b`, then bidirected `a-b`):",
            "",
            ", ".join(f"`{k}`" for k in s["minimal_invalid"]),
            "",
            f"Derivations on the {len(s['maximal_valid'])} maximal valid "
            "ADMGs:",
            "",
        ]
        for key, lines in s["derivations"].items():
            out.append(f"- `{key}`")
            for line in lines or ["(no route)"]:
                out.append(f"  - {line}")
    return "\n".join(out) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(prog="report")
    parser.add_argument("--tables", type=Path, required=True)
    parser.add_argument("--separation", type=Path, required=True)
    parser.add_argument("--criteria", type=Path, required=True)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    lean = _load(args.lean) if args.lean else {}
    data = collect(args.tables, args.separation, args.criteria, lean)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "nontrivial.json").write_text(
        json.dumps(data, indent=2) + "\n"
    )
    (args.out / "report.md").write_text(_markdown(data))


if __name__ == "__main__":
    main()
