"""Functional novelty against the original identification procedures."""

from collections.abc import Iterable
from dataclasses import dataclass, field
from typing import Any

from id_formulas import Expr

from discovery.dag import Dag
from linear_id import DiscreteModel, span_solve
from linear_id.gap import functional_classes

from .baselines.library import Library
from .hiprof_to_expr import to_expr
from .problem import Problem


@dataclass
class FunctionalNovelty:
    """One-based positions in verified_formulas, including repeated proposals."""

    novel_classes: list[list[int]] = field(default_factory=list)
    library_matches: list[int] = field(default_factory=list)
    unchecked_formulas: list[dict[str, Any]] = field(default_factory=list)


def _representatives(problem: Problem, terms: list[Expr]) -> list[int]:
    """Use gap_record's binary model and term limit from linear_id_nontrivial."""
    if len(terms) > 5000:
        raise ValueError("Functional comparison exceeds 5000 terms.")
    # Only simplex identities are needed, so the directed part suffices for ADMGs.
    graph, query = problem.graph, problem.query
    model = DiscreteModel(Dag.build(graph.nodes, graph.directed))
    (treatment,) = query.treatments
    (outcome,) = query.outcomes
    return functional_classes(
        span_solve(model, treatment, outcome, 1, 1, terms)
    )


def filter_novel(
    problem: Problem, formulas: Iterable[tuple[int, str]], library: Library
) -> FunctionalNovelty:
    """Keep classes with no library member, using gap_record's simplex test."""
    result = FunctionalNovelty()
    if library.status not in ("ok", "no_formulas"):
        result.unchecked_formulas = [
            {"index": i, "reason": library.status} for i, _ in formulas
        ]
        return result

    # Library terms come first, so a covered class has a library representative.
    terms = [record.formula_ast for record in library.records]
    boundary = len(terms)
    columns = {term.canonical_key(): j for j, term in enumerate(terms)}
    candidates = {}
    for i, formula in formulas:
        try:
            term = to_expr(formula)
        except ValueError as exc:
            result.unchecked_formulas.append({"index": i, "reason": str(exc)})
            continue
        j = columns.setdefault(term.canonical_key(), len(terms))
        if j == len(terms):
            terms.append(term)
        if j < boundary:
            result.library_matches.append(i)
        else:
            candidates[i] = j

    if not candidates:
        return result
    try:
        representatives = _representatives(problem, terms)
    except (ValueError, RuntimeError, ArithmeticError) as exc:
        result.unchecked_formulas.extend(
            {"index": i, "reason": str(exc)} for i in candidates
        )
        return result

    classes: dict[int, list[int]] = {}
    for i, j in candidates.items():
        representative = representatives[j]
        if representative < boundary:
            result.library_matches.append(i)
        else:
            classes.setdefault(representative, []).append(i)
    result.library_matches.sort()
    result.novel_classes = list(classes.values())
    return result
