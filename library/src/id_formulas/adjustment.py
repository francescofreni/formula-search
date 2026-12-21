"""Procedure C: complete (generalized) adjustment, Shpitser et al. (2010); Perković et al. (2018).

For a DAG with a single treatment ``T`` and outcome ``Y`` let

* ``cn(T, Y)`` be the nodes other than ``T`` on a directed path from ``T`` to ``Y``
  (empty when ``Y`` is not a descendant of ``T``);
* ``Forb(T, Y; G) = cn ∪ De(cn) ∪ {T}`` the *forbidden* nodes;
* ``G^pbd`` the *proper back-door graph*: ``G`` without the edges ``T → W``, ``W ∈ cn``.

A set ``Z ⊆ V∖{T,Y}`` satisfies the adjustment criterion iff ``Z ∩ Forb = ∅`` and
``Z`` d-separates ``T`` and ``Y`` in ``G^pbd``. The criterion is sound and
complete: these are exactly the sets for which, in every model compatible with ``G``::

    P(y | do(t)) = Σ_z P(y | t, z) P(z)        (= P(y | t) when Z = ∅).

Every classical back-door set is an adjustment set, so back-door formulas reappear
here and the registry merges both derivations into one record.

Complexity matches :mod:`id_formulas.backdoor`: ``2^|E|`` d-separation tests over
the eligible covariates ``E = V∖({T,Y} ∪ Forb)``, guarded by ``max_eligible``.
Validation enumerates the non-causal paths explicitly.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field
from itertools import combinations
from typing import Any, Optional

from .backdoor import (
    DEFAULT_MAX_ELIGIBLE,
    _check_candidate,
    adjustment_expression,
    adjustment_formula_checks,
    satisfies_backdoor,
)
from .exceptions import EnumerationLimitError
from .expressions import Expr
from .graph import DAG, Path, validate_query
from .references import COMPLETE_ADJUSTMENT
from .registry import Derivation

CRITERION = (
    "Adjustment criterion (Shpitser et al., 2010; Perković et al., 2018): (i) no element of Z is in "
    "Forb(T,Y;G), the descendants of nodes other than T on directed paths from T to Y; (ii) Z blocks "
    "every non-causal path between T and Y (equivalently, d-separates T and Y in the proper "
    "back-door graph)."
)


def causal_nodes(graph: DAG, treatment: str, outcome: str) -> frozenset[str]:
    """``cn(T, Y)``: nodes other than ``T`` that lie on a directed path from ``T`` to ``Y``."""
    validate_query(graph, treatment, outcome)
    if outcome not in graph.descendants(treatment):
        return frozenset()
    return (graph.descendants(treatment) & graph.ancestral_closure(outcome)) | {outcome}


def forbidden_set(graph: DAG, treatment: str, outcome: str) -> frozenset[str]:
    """``Forb(T, Y; G) = cn ∪ De(cn) ∪ {T}``."""
    cn = causal_nodes(graph, treatment, outcome)
    out = set(cn) | {treatment}
    for w in cn:
        out |= graph.descendants(w)
    return frozenset(out)


def proper_backdoor_graph(graph: DAG, treatment: str, outcome: str) -> DAG:
    """``G`` without the first edge ``T → W`` of every directed path from ``T`` to ``Y``."""
    cn = causal_nodes(graph, treatment, outcome)
    return graph.remove_edges((treatment, w) for w in graph.children(treatment) & cn)


def eligible_adjustment_covariates(
    graph: DAG, treatment: str, outcome: str, *, observed: Optional[Iterable[str]] = None
) -> tuple[str, ...]:
    """``V ∖ ({T, Y} ∪ Forb)``: the only variables an adjustment set may contain.

    ``observed`` restricts the candidates to the observed nodes when ``graph`` is the
    canonical DAG of an ADMG (see :meth:`~id_formulas.admg.ADMG.canonical_dag`).
    """
    excluded = forbidden_set(graph, treatment, outcome) | {outcome}
    keep = frozenset(graph.nodes) if observed is None else frozenset(observed)
    return tuple(v for v in graph.nodes if v not in excluded and v in keep)


def satisfies_adjustment(graph: DAG, treatment: str, outcome: str, zs: Iterable[str]) -> bool:
    """Adjustment criterion via d-separation in the proper back-door graph."""
    zs = _check_candidate(graph, treatment, outcome, zs)
    if zs & forbidden_set(graph, treatment, outcome):
        return False
    return proper_backdoor_graph(graph, treatment, outcome).d_separated({treatment}, {outcome}, zs)


def non_causal_paths(graph: DAG, treatment: str, outcome: str) -> list[Path]:
    """Every simple path between ``T`` and ``Y`` that is not a directed path ``T → … → Y``."""
    validate_query(graph, treatment, outcome)
    return [p for p in graph.simple_paths(treatment, outcome) if not graph.is_directed_path(p)]


def satisfies_adjustment_by_paths(
    graph: DAG, treatment: str, outcome: str, zs: Iterable[str], paths: Optional[list[Path]] = None
) -> bool:
    """Adjustment criterion in its original path form (Shpitser et al., 2010).

    Independent of the proper back-door graph and of d-separation; used to validate results.
    """
    zs = _check_candidate(graph, treatment, outcome, zs)
    if zs & forbidden_set(graph, treatment, outcome):
        return False
    if paths is None:
        paths = non_causal_paths(graph, treatment, outcome)
    return all(graph.path_is_blocked(p, zs) for p in paths)


def enumerate_adjustment_sets(
    graph: DAG,
    treatment: str,
    outcome: str,
    *,
    max_eligible: Optional[int] = DEFAULT_MAX_ELIGIBLE,
    observed: Optional[Iterable[str]] = None,
) -> list[frozenset[str]]:
    """All valid adjustment sets, ordered by size and then by sorted names."""
    eligible = eligible_adjustment_covariates(graph, treatment, outcome, observed=observed)
    if max_eligible is not None and len(eligible) > max_eligible:
        raise EnumerationLimitError(
            f"{len(eligible)} eligible covariates means 2^{len(eligible)} subsets to test; "
            f"raise max_eligible (currently {max_eligible}) or pass max_eligible=None to proceed"
        )
    pbd = proper_backdoor_graph(graph, treatment, outcome)
    return [
        frozenset(combo)
        for k in range(len(eligible) + 1)
        for combo in combinations(eligible, k)
        if pbd.d_separated({treatment}, {outcome}, combo)
    ]


@dataclass
class AdjustmentAnalysis:
    """Result of enumerating the adjustment sets of a query."""

    treatment: str
    outcome: str
    causal_nodes: tuple[str, ...]
    forbidden: tuple[str, ...]
    eligible_covariates: tuple[str, ...]
    valid_sets: list[frozenset[str]]
    non_causal_paths: Optional[list[Path]] = None
    formulas: list[tuple[Expr, Derivation]] = field(default_factory=list)

    def metadata(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "causal_nodes": list(self.causal_nodes),
            "forbidden": list(self.forbidden),
            "eligible_covariates": list(self.eligible_covariates),
            "subsets_examined": 2 ** len(self.eligible_covariates),
            "valid_adjustment_sets": [sorted(z) for z in self.valid_sets],
        }
        if self.non_causal_paths is not None:
            out["non_causal_paths"] = [list(p) for p in self.non_causal_paths]
        return out


def analyze_adjustment(
    graph: DAG,
    treatment: str,
    outcome: str,
    *,
    validate: bool = True,
    max_eligible: Optional[int] = DEFAULT_MAX_ELIGIBLE,
    observed: Optional[Iterable[str]] = None,
) -> AdjustmentAnalysis:
    """Enumerate all adjustment sets and build one adjustment formula per set.

    ``observed`` restricts the candidates to the observed nodes when ``graph`` is the
    canonical DAG of an ADMG; the criterion is then the adjustment criterion for DAGs
    with latent variables (Shpitser et al., 2010; van der Zander et al., 2019).
    """
    eligible = eligible_adjustment_covariates(graph, treatment, outcome, observed=observed)
    forbidden = forbidden_set(graph, treatment, outcome)
    cn = causal_nodes(graph, treatment, outcome)
    valid = enumerate_adjustment_sets(graph, treatment, outcome, max_eligible=max_eligible, observed=observed)
    paths = non_causal_paths(graph, treatment, outcome) if validate else None
    pbd = proper_backdoor_graph(graph, treatment, outcome)
    analysis = AdjustmentAnalysis(
        treatment=treatment,
        outcome=outcome,
        causal_nodes=tuple(sorted(cn)),
        forbidden=tuple(sorted(forbidden)),
        eligible_covariates=eligible,
        valid_sets=valid,
        non_causal_paths=paths,
    )
    for zs in valid:
        expr = adjustment_expression(treatment, outcome, zs)
        details: dict[str, Any] = {
            "adjustment_set": sorted(zs),
            "minimal": not any(other < zs for other in valid),
            "is_backdoor_set": satisfies_backdoor(graph, treatment, outcome, zs),
            "criterion": CRITERION,
            "causal_nodes": sorted(cn),
            "forbidden": sorted(forbidden),
            "eligible_covariates": list(eligible),
        }
        checks: dict[str, bool] = {}
        if validate:
            assert paths is not None
            blocked_by = []
            for p in paths:
                hit = graph.blocking_node(p, zs)
                blocked_by.append(
                    {"path": list(p), "blocked_at": hit[0] if hit else None, "reason": hit[1] if hit else None}
                )
            details["non_causal_paths"] = blocked_by
            checks = {
                "subset_of_eligible_covariates": zs <= set(eligible),
                "no_forbidden_node": not (zs & forbidden),
                "d_separated_in_proper_backdoor_graph": pbd.d_separated({treatment}, {outcome}, zs),
                "blocks_every_non_causal_path": all(b["blocked_at"] is not None for b in blocked_by),
                **adjustment_formula_checks(treatment, outcome, zs, expr),
            }
        analysis.formulas.append((expr, Derivation(COMPLETE_ADJUSTMENT, details, checks)))
    return analysis
