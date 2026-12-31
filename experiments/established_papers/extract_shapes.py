"""Extract Yahang's shapes and bindings from a saved pipeline result."""

import argparse
import json
from collections.abc import Iterator
from pathlib import Path
from typing import Any

from id_formulas import expressions as ex
from id_formulas.discovered import ROLE_NAMES

from discovery.terms import ROLES, as_term, shape_of, term_json
from experiments._runner.storage import read_json
from formula_search.baselines.library import load_library, supports_query
from formula_search.hiprof_to_expr import to_expr
from formula_search.novelty import filter_novel
from formula_search.problem import Problem


def _fields(expr: ex.Expr) -> Iterator[frozenset[str]]:
    if isinstance(expr, ex.Prob):
        yield expr.target
        yield expr.given
    elif isinstance(expr, ex.Sum):
        yield expr.over
        yield from _fields(expr.body)
    elif isinstance(expr, ex.Product):
        for factor in expr.factors:
            yield from _fields(factor)
    elif isinstance(expr, ex.Ratio):
        yield from _fields(expr.numerator)
        yield from _fields(expr.denominator)


def _groups(expr: ex.Expr, variables: list[str]) -> list[list[str]]:
    """Only variables that occur together in every field can share a role."""
    fields = list(_fields(expr))
    groups: dict[tuple[bool, ...], list[str]] = {}
    for v in variables:
        pattern = tuple(v in field for field in fields)
        groups.setdefault(pattern, []).append(v)
    return list(groups.values())


def _limit(expr: ex.Expr) -> int:
    return len(ROLES) if as_term(expr) else len(ROLE_NAMES)


def extract(formula: str, treatment: str, outcome: str) -> dict[str, Any]:
    """Keep the original expression even when the extractor runs out of roles."""
    try:
        expr = to_expr(formula)
    except ValueError as error:
        return {"error": str(error)}

    record = {"expr": expr.to_dict()}
    query = {"T": [treatment], "Y": [outcome]}
    if expr.free_variables() - {treatment, outcome}:
        return {**record, "error": "Unexpected free variables for this query."}
    variables = sorted(expr.bound_variables() - {treatment, outcome})
    groups = [[v] for v in variables]
    if len(groups) > len(ROLES):
        grouped = _groups(expr, variables)
        if len(grouped) <= len(ROLES) or len(groups) > _limit(expr):
            groups = grouped

    # Temporary names prevent collisions, e.g. when the treatment is A.
    names = {f"V{i}": group for i, group in enumerate(groups)}
    mapping = {**query, **names}
    compact = ex.bind_sets(
        expr, {v: [k] for k, vs in mapping.items() for v in vs}
    )
    limit = _limit(compact)
    if len(names) > limit:
        return {
            **record,
            "error": f"Needs {len(names)} roles, limit is {limit}.",
        }

    shape, roles = shape_of(compact)
    if set(roles.values()) != set(names):
        return {**record, "error": "Incomplete or conflicting role binding."}
    template = ex.normalize(
        ex.rename(compact, {v: r for r, v in roles.items()})
    )
    binding = {role: names[v] for role, v in roles.items()}
    restored = ex.bind_sets(template, {**query, **binding})
    if (
        ex.render(template) != shape
        or restored.canonical_key() != expr.canonical_key()
    ):
        raise ValueError(f"Binding did not reconstruct {formula}")
    return {
        **record,
        "shape": shape,
        "binding": binding,
        "template": term_json(template),
    }


def extract_run(data: dict[str, Any]) -> dict[str, Any]:
    if "verified_formulas" in data:
        problem = data["config"]["problem"]
        formulas = list(enumerate(data["verified_formulas"], 1))
    else:
        # Legacy shape files contain the original formulas and their indices.
        problem = data["problem"]
        formulas = [(r["index"], r["formula"]) for r in data["formulas"]]
    task = Problem.parse(**problem)
    query = task.query
    if not supports_query(query):
        raise ValueError("Expected a target of the form p(Y | do(T)).")
    (treatment,) = query.treatments
    (outcome,) = query.outcomes
    if "novel_classes" in data:
        classes = data["novel_classes"]
        unchecked = data.get("unchecked_formulas", [])
    else:
        result = filter_novel(task, formulas, load_library(task.graph, query))
        classes, unchecked = result.novel_classes, result.unchecked_formulas
    novel = {i for members in classes for i in members}
    records = [
        {"index": i, "formula": f, **extract(f, treatment, outcome)}
        for i, f in formulas
        if i in novel
    ]
    return {
        "problem": problem,
        "T": treatment,
        "Y": outcome,
        "novel_classes": classes,
        "unchecked_formulas": unchecked,
        "formulas": records,
    }


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        result = extract_run(read_json(args.json))
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
