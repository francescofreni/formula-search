"""Search for identifying formulas and score their validity domains."""

import json
from dataclasses import asdict, dataclass, field
from itertools import combinations, pairwise
from operator import itemgetter
from statistics import fmean
from typing import Any

from id_formulas import EnumerationLimitError

from distance_metric import DistanceConfig, estimate_pairwise_distances

from . import astar, derivation
from .agentic.evaluation import ProposalVerdict, RunResult
from .agentic.model import Model
from .baselines import identify
from .baselines.library import (
    LibraryFormula,
    UnsupportedFormula,
    library_formulas,
)
from .derivation import Derivation
from .docalculus import Query
from .evaluator import json_value
from .graph import ADMG
from .problem import PipelineInput, Problem, SearchMethod

__all__ = [
    "PipelineInput",
    "PipelineOutput",
    "Problem",
    "SearchMethod",
    "check_distances",
    "run",
]


@dataclass(frozen=True)
class PipelineOutput:
    """Formulas in discovery order, their evidence and distance scores."""

    config: PipelineInput
    verified_formulas: list[str]
    distances: dict[str, Any] = field(kw_only=True)
    derivations: list[Derivation] = field(default_factory=list)
    proposals: list[ProposalVerdict] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        """Return JSON-ready results, including the full search settings."""
        return {
            "config": json_value(vars(self.config)),
            "verified_formulas": self.verified_formulas.copy(),
            "derivations": json_value(self.derivations),
            "proposals": json_value(self.proposals),
            "distances": json_value(self.distances),
        }

    def to_json(self, *, indent: int | None = None) -> str:
        return json.dumps(self.to_dict(), indent=indent)


def run(
    config: PipelineInput, *, model: Model | None = None
) -> PipelineOutput:
    """Score the verified formulas once, regardless of the search method."""
    graph, query = config.problem.graph, config.problem.query
    proofs: list[Derivation] = []
    proposals: list[ProposalVerdict] = []
    if config.method in (SearchMethod.ONE_STEP, SearchMethod.BEST_FIRST):
        result = _run_agent(config, model=model)
        formulas = result.verified_formulas
        proposals = result.proposals
    else:
        proofs = _run_symbolic(config)
        formulas = [proof.formula for proof in proofs]

    return PipelineOutput(
        config,
        formulas,
        distances=check_distances(
            graph, query, formulas, library_dir=config.library
        ),
        derivations=proofs,
        proposals=proposals,
    )


def _run_symbolic(config: PipelineInput) -> list[Derivation]:
    graph, query = config.problem.graph, config.problem.query
    if config.method == SearchMethod.COMPLETE:
        derive = derivation.derive
    elif config.method == SearchMethod.ASTAR:
        derive = astar.derive
    else:
        raise ValueError(f"Unknown search method: {config.method}")
    if type(config.bound) is not int or config.bound < 0:
        raise ValueError("Complete search and A* require a nonnegative bound.")
    return derive(
        graph,
        query.treatments,
        query.outcomes,
        config.bound,
        conditions=query.conditions,
    )


def _run_agent(
    config: PipelineInput, *, model: Model | None = None
) -> RunResult:
    """Run an agent on a fully observed DAG."""
    from .agentic.best_first import __main__ as best_first
    from .agentic.one_step import __main__ as one_step

    graph, query = config.problem.graph, config.problem.query
    if config.bound is not None:
        raise ValueError(
            "Agents do not use bound. Use max_steps for best-first search."
        )
    if config.method == SearchMethod.ONE_STEP:
        return one_step.run(
            graph,
            query,
            config.prompt,
            model=model,
            reasoning=config.reasoning,
        )
    if config.method == SearchMethod.BEST_FIRST:
        return best_first.run(
            graph,
            query,
            config.max_steps,
            model=model,
            option_seed=config.seed,
            reasoning=config.reasoning,
        )
    raise ValueError(f"Expected an agentic method, got {config.method}")


def _library_references(
    graph: ADMG, query: Query, library_dir: str | None
) -> tuple[list[LibraryFormula], str]:
    try:
        library = library_formulas(graph, query, library_dir)
    except EnumerationLimitError:
        return [], "enumeration_limit"
    except UnsupportedFormula:
        return [], "unsupported_formula"
    if library:
        return library, "ok"
    if (
        query.conditions
        or len(query.treatments) != 1
        or len(query.outcomes) != 1
    ):
        return [], "unsupported_query"
    return [], "no_formulas"


def check_distances(
    graph: ADMG,
    query: Query,
    formulas: list[str],
    *,
    library_dir: str | None = None,
) -> dict[str, Any]:
    """Compare verified formulas to each other and to available baselines."""
    baseline = identify(
        str(graph), query.treatments, query.outcomes, query.conditions
    )
    library, library_status = _library_references(graph, query, library_dir)
    references = [record.formula for record in library]
    # Share verification work, but count repeated submissions in every mean.
    unique = set(formulas + references)
    if baseline is not None:
        unique.add(baseline)
    distances = {(f, f): 0.0 for f in unique}
    if formulas and len(unique) > 1:
        # Consecutive arrows force a unique order. Only edge order varies.
        order = graph.topological_order()
        forced = all(edge in graph.directed for edge in pairwise(order))
        config = DistanceConfig(
            graph=str(graph),
            target=str(query),
            formulas=sorted(unique),
            topological_order=order if forced else None,
            include_bidirected=False,
        )
        for (a, b), value in estimate_pairwise_distances(config).items():
            distances[a, b] = distances[b, a] = value

    def mean_pairwise(group: list[str]) -> float:
        if len(group) < 2:
            return 0.0
        return fmean(distances[pair] for pair in combinations(group, 2))

    baseline_distances = [
        {"formula": f, "distance": distances[f, baseline]}
        for f in formulas
        if baseline is not None
    ]

    def compare_to_library(formula: str) -> dict[str, Any]:
        scores = {
            record.formula_id: distances[formula, record.formula]
            for record in library
        }
        nearest = min(scores.values())
        return {
            "formula": formula,
            "distances": scores,
            "nearest_distance": nearest,
            "nearest_formula_ids": [
                fid for fid, score in scores.items() if score == nearest
            ],
        }

    return {
        "baseline_formula": baseline,
        "library_status": library_status,
        "library_formulas": [asdict(record) for record in library],
        "library_distances": (
            [compare_to_library(f) for f in formulas] if library else []
        ),
        "mean_pairwise_distance_with_library": (
            mean_pairwise([*formulas, *references])
            if formulas and library
            else None
        ),
        "mean_pairwise_distance": mean_pairwise(formulas),
        "mean_pairwise_distance_with_baseline": (
            mean_pairwise([*formulas, baseline])
            if baseline is not None
            else None
        ),
        "pairwise_distances": [
            {"formula_a": a, "formula_b": b, "distance": distances[a, b]}
            for a, b in combinations(formulas, 2)
        ],
        "baseline_distances": baseline_distances,
        "farthest_from_baseline": max(
            baseline_distances, key=itemgetter("distance"), default=None
        ),
    }
