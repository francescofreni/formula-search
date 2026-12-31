"""Offline certification of saved formulas before discovery abstracts them."""

from pathlib import Path
from typing import Any

from experiments._runner.storage import atomic_text, read_json, write_json
from experiments.lean_proofs.archive import (
    MODULES,
    ROOT,
    expanded,
    match,
    specialize,
)
from experiments.lean_proofs.criteria import candidate
from experiments.lean_proofs.explain import application
from formula_search.lean import (
    LeanProject,
    UnsupportedFormula,
    certify,
    check,
    from_hiprof,
)
from formula_search.lean.explain import derivation
from formula_search.problem import Problem


def certificate(
    problem: Problem, formula: str, project: LeanProject, *, reuse: bool = True
) -> tuple[dict[str, Any], str | None, str | None]:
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
            return (
                {**row, "status": "unsupported", "detail": str(exc)},
                None,
                None,
            )
        found = match(
            graph, next(iter(q.treatments)), next(iter(q.outcomes)), expr
        )
        if found:
            shape, binding = found
            source = specialize(graph, shape, binding, expr)
            verdict = check(source, project, modules=MODULES)
            if verdict.accepted:
                return (
                    {
                        **row,
                        "status": "verified",
                        "route": "archive",
                        "shape": shape.name,
                        "binding": binding,
                        "nodes": expanded(graph).topological_order(),
                        "criterion": shape.criterion,
                        "positivity": "all local tables",
                    },
                    source,
                    application(graph, shape, binding),
                )
            row["archive_error"] = verdict.output
    result = certify(graph, q, formula, project=project, generalize=True)
    explanation = None
    if result.verified and result.proof:
        row["candidate"] = candidate(problem, result.proof)
        explanation = derivation(graph, result.proof)
    return (
        {
            **row,
            "status": result.status,
            "route": result.route,
            "detail": result.detail,
            "positivity": "observed marginal",
        },
        result.lean,
        explanation,
    )


def _write_proof(
    out: Path, problem: Problem, row: dict[str, Any], body: str
) -> None:
    lean = Path(row["file"])
    row["proof"] = lean.with_suffix(".md").name
    links = [f"[Lean certificate]({lean.name})"]
    if "shape" in row:
        shape = row["shape"]
        lemma = f"{shape}_Sufficient.lean"
        source = ROOT / "Proofs" / shape / "Sufficient.lean"
        atomic_text(out / lemma, source.read_text(encoding="utf-8"))
        links.append(f"[General theorem and proof]({lemma})")
    lines = [
        f"# Proof of identification for `{problem.query}`",
        f"**Graph:** `{problem.graph}`",
        f"**Submitted formula:** `{row['formula']}`",
        "Assume finite variable domains and "
        + (
            "strictly positive local probability tables."
            if "shape" in row
            else "a strictly positive observed marginal."
        ),
    ]
    if problem.graph.bidirected:
        lines.append(
            "Each bidirected edge represents one hidden common parent of its endpoints."
        )
    lines.extend(
        [
            body,
            "## Conclusion",
            f"`{problem.query} = {row['formula']}`",
            "Lean checked the linked certificate. This explanation is generated from its proof data.",
            " · ".join(links),
        ]
    )
    atomic_text(out / row["proof"], "\n\n".join(lines) + "\n")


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
        row, source, explanation = certificate(
            problem, formula, project, reuse=reuse
        )
        if source and row["status"] == "verified":
            row["file"] = f"Formula{i:04d}.lean"
            atomic_text(out / row["file"], source)
            assert explanation is not None
            _write_proof(out, problem, row, explanation)
        rows.append({"index": i, **row})
        print(i, row["status"], row.get("route"), flush=True)
    write_json(
        out / "certificates.json", {"problem": original, "formulas": rows}
    )
    index = [
        f"# Identification proofs for `{problem.query}`",
        f"Graph: `{problem.graph}`",
    ]
    for row in rows:
        label = f"Formula {row['index']}"
        if "proof" in row:
            label = f"[{label}]({row['proof']})"
        index.append(f"- {label} — {row['status']}: `{row['formula']}`")
    atomic_text(out / "proofs.md", "\n\n".join(index) + "\n")
