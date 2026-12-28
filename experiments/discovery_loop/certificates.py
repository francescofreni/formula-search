"""Offline certification of saved formulas before discovery abstracts them."""

from pathlib import Path
from typing import Any

from experiments._runner.storage import atomic_text, read_json, write_json
from experiments.lean_proofs.archive import (
    MODULES,
    expanded,
    match,
    specialize,
)
from experiments.lean_proofs.criteria import candidate
from formula_search.lean import (
    LeanProject,
    UnsupportedFormula,
    certify,
    check,
    from_hiprof,
)
from formula_search.problem import Problem


def certificate(
    problem: Problem, formula: str, project: LeanProject, *, reuse: bool = True
) -> tuple[dict[str, Any], str | None]:
    """Prefer a checked instantiation; fall through on mismatch or failure."""
    graph, q = problem.graph, problem.query
    row: dict[str, Any] = {"formula": formula}
    if (
        reuse
        and len(q.treatments) == len(q.outcomes) == 1
        and not q.conditions
    ):
        try:
            expr = from_hiprof(formula)
        except (UnsupportedFormula, ValueError) as exc:
            return {**row, "status": "unsupported", "detail": str(exc)}, None
        found = match(
            graph, next(iter(q.treatments)), next(iter(q.outcomes)), expr
        )
        if found:
            shape, binding = found
            source = specialize(graph, shape, binding, expr)
            verdict = check(source, project, modules=MODULES)
            if verdict.accepted:
                return {
                    **row,
                    "status": "verified",
                    "route": "archive",
                    "shape": shape.name,
                    "binding": binding,
                    "nodes": expanded(graph).topological_order(),
                    "criterion": shape.criterion,
                    "positivity": "all local tables",
                }, source
            row["archive_error"] = verdict.output
    result = certify(graph, q, formula, project=project, generalize=True)
    if result.verified and result.proof:
        row["candidate"] = candidate(problem, result.proof)
    return {
        **row,
        "status": result.status,
        "route": result.route,
        "detail": result.detail,
        "positivity": "observed marginal",
    }, result.lean


def certify_run(path: Path, out: Path, *, reuse: bool = True) -> None:
    project = LeanProject.find()
    if not project:
        raise RuntimeError("Set PEARL_DOCALCULUS_DIR to a built Lean project")
    data = read_json(path)
    original = data["config"]["problem"]
    problem = Problem.parse(**original)
    out.mkdir(parents=True, exist_ok=False)
    rows = []
    for i, formula in enumerate(data["verified_formulas"], 1):
        row, source = certificate(problem, formula, project, reuse=reuse)
        if source and row["status"] == "verified":
            row["file"] = f"Formula{i:04d}.lean"
            atomic_text(out / row["file"], source)
        rows.append({"index": i, **row})
        print(i, row["status"], row.get("route"), flush=True)
    write_json(
        out / "certificates.json", {"problem": original, "formulas": rows}
    )
