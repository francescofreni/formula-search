"""Build discovery-loop validity tables from saved search results, offline."""

import argparse
from pathlib import Path
from time import perf_counter
from typing import Any

from discovery.terms import ROLES, formula, summed_roles
from experiments._runner.storage import read_json, write_json
from experiments.established_papers.extract_shapes import extract_run
from linear_id.admg import admgs, minimal_invalid, oracle_for, validity_table


def collect_shapes(
    records: list[dict[str, Any]],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Keep the source positions for every distinct, supported shape."""
    shapes: dict[str, dict[str, Any]] = {}
    skipped = []
    for record in records:
        index = record["index"]
        if "error" in record:
            skipped.append({"index": index, "error": record["error"]})
            continue
        term = record["template"]
        if len(summed_roles(term)) > len(ROLES):
            skipped.append(
                {"index": index, "error": "Table supports at most two roles."}
            )
            continue
        shape = record["shape"]
        entry = shapes.setdefault(
            shape, {"shape": shape, "term": term, "indices": []}
        )
        entry["indices"].append(index)
    return [shapes[key] for key in sorted(shapes)], skipped


def table(entry: dict[str, Any]) -> dict[str, Any]:
    """Yahang's linear_id_nontrivial.table, with the same on-disk format."""
    expr = formula(entry["term"])
    nodes = ("T", "Y", *summed_roles(entry["term"]))
    start = perf_counter()
    graphs = admgs(nodes)
    result = validity_table(graphs, oracle_for(expr, "T", "Y"), expr)
    return {
        "shape": entry["shape"],
        "term": entry["term"],
        "nodes": nodes,
        "graphs": len(graphs),
        "valid": sum(e.valid for e in result.values()),
        "checked": sum(e.checked for e in result.values()),
        "minimal_invalid": minimal_invalid(result),
        "seconds": perf_counter() - start,
        "table": {key: vars(e) for key, e in result.items()},
    }


def maximal_graphs(table: dict[str, Any]) -> list[str]:
    """The valid graphs of a table that are not contained in another."""
    edges = {
        key: frozenset(e for part in key.split("|") for e in part.split(","))
        - {""}
        for key, entry in table.items()
        if entry["valid"]
    }
    kept: list[tuple[str, frozenset[str]]] = []
    for key, es in sorted(edges.items(), key=lambda x: -len(x[1])):
        if not any(es < other for _, other in kept):
            kept.append((key, es))
    return [key for key, _ in kept]


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    data = read_json(args.json)
    if "verified_formulas" in data or "novel_classes" not in data:
        data = extract_run(data)
    shapes, skipped = collect_shapes(data["formulas"])
    skipped.extend(
        {"index": row["index"], "error": row["reason"]}
        for row in data["unchecked_formulas"]
    )
    args.out.mkdir(parents=True)
    write_json(args.out / "shapes.json", shapes)
    write_json(args.out / "skipped.json", skipped)
    print(f"{len(shapes)} shapes, {len(skipped)} formulas skipped", flush=True)
    for index, entry in enumerate(shapes):
        result = table(entry)
        name = f"table_{index:02d}.json"
        write_json(args.out / name, result)
        print(
            f"{name}  {result['valid']}/{result['graphs']} valid, "
            f"{result['checked']} checked in {result['seconds']:.1f}s",
            flush=True,
        )


if __name__ == "__main__":
    main()
