"""Search for identifying formulas and score their validity domains."""

import json
from collections.abc import Callable, Iterator
from dataclasses import asdict, dataclass, field
from itertools import combinations, pairwise
from operator import itemgetter
from typing import Any

import numpy as np

from distance_metric import DistanceConfig
from distance_metric.estimator import (
    estimate_profiles,
    mean_pairwise,
    profile_distance,
)
from linear_id.dictionary import PROCEDURES

from . import astar, derivation, enumeration
from .agentic.evaluation import ProposalVerdict, RunResult
from .agentic.model import Model
from .agentic.providers import create_search_model
from .baselines import identify
from .baselines.library import (
    Library,
    LibraryFormula,
    UnsupportedFormula,
    load_library,
)
from .derivation import Derivation
from .docalculus import Query
from .evaluator import json_value
from .graph import ADMG
from .novelty import FunctionalNovelty, filter_novel
from .problem import PipelineInput, Problem, SearchMethod

__all__ = [
    "PipelineInput",
    "PipelineOutput",
    "Problem",
    "SearchMethod",
    "check_distances",
    "score_runs",
    "run",
]


@dataclass(frozen=True)
class PipelineOutput:
    """Formulas in discovery order, their evidence and distance scores."""

    config: PipelineInput
    verified_formulas: list[str]
    novelty: FunctionalNovelty = field(kw_only=True)
    distances: dict[str, Any] = field(kw_only=True)
    derivations: list[Derivation] = field(default_factory=list)
    proposals: list[ProposalVerdict] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        """Return JSON-ready results, including the full search settings."""
        return {
            "config": json_value(vars(self.config)),
            "verified_formulas": self.verified_formulas.copy(),
            "functional_baseline": list(PROCEDURES),
            **asdict(self.novelty),
            "derivations": json_value(self.derivations),
            "proposals": json_value(self.proposals),
            "distances": json_value(self.distances),
        }

    def to_json(self, *, indent: int | None = None) -> str:
        return json.dumps(self.to_dict(), indent=indent)


def run(
    config: PipelineInput, *, model: Model | None = None
) -> PipelineOutput:
    """Search once, filter functional classes, and score all verified formulas."""
    graph, query = config.problem.graph, config.problem.query
    proofs: list[Derivation] = []
    proposals: list[ProposalVerdict] = []
    if config.method == SearchMethod.ENUMERATION:
        if config.bound is not None:
            raise ValueError("Enumeration does not use a proof-cost bound.")
        formulas = enumeration.enumerate_formulas(graph, query)
    elif config.method in (SearchMethod.ONE_STEP, SearchMethod.BEST_FIRST):
        result = _run_agent(config, model=model)
        formulas = result.verified_formulas
        proposals = result.proposals
    else:
        proofs = _run_symbolic(config)
        formulas = [proof.formula for proof in proofs]

    library = load_library(graph, query)
    novelty = filter_novel(config.problem, enumerate(formulas, 1), library)
    return PipelineOutput(
        config,
        formulas,
        novelty=novelty,
        distances=check_distances(
            graph, query, formulas, library=library, library_dir=config.library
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
    graph.require_dag()
    if model is None:
        model = create_search_model(config)
    if config.method == SearchMethod.ONE_STEP:
        return one_step.run(graph, query, config.prompt, model=model)
    return best_first.run(
        graph, query, config.max_steps, model=model, option_seed=config.seed
    )


def check_distances(
    graph: ADMG,
    query: Query,
    formulas: list[str],
    *,
    library: Library | None = None,
    library_dir: str | None = None,
) -> dict[str, Any]:
    """Compare verified formulas to each other and to available baselines."""
    return next(
        score_runs(
            graph, query, [formulas], library=library, library_dir=library_dir
        )
    )


def score_runs(
    graph: ADMG,
    query: Query,
    runs: list[list[str]],
    *,
    library: Library | None = None,
    library_dir: str | None = None,
    estimate: Callable[
        [DistanceConfig], dict[str, np.ndarray]
    ] = estimate_profiles,
) -> Iterator[dict[str, Any]]:
    """Share one library and the same sampled chains across runs of a query."""
    baseline = identify(
        str(graph), query.treatments, query.outcomes, query.conditions
    )
    if library is None or library_dir is not None:
        library = load_library(graph, query, library_dir)
    library_status = library.status
    try:
        references = library.translated(query)
    except UnsupportedFormula:
        references, library_status = [], "unsupported_formula"
    unique = {record.formula for record in references}
    for formulas in runs:
        unique.update(formulas)
    if baseline is not None:
        unique.add(baseline)
    profiles = {}
    if any(runs) and len(unique) > 1:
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
        profiles = estimate(config)

    for formulas in runs:
        yield _scores(formulas, baseline, references, library_status, profiles)


def _scores(
    formulas: list[str],
    baseline: str | None,
    library: list[LibraryFormula],
    library_status: str,
    profiles: dict[str, np.ndarray],
) -> dict[str, Any]:
    references = [record.formula for record in library]

    def distance(a: str, b: str) -> float:
        return 0.0 if a == b else profile_distance(profiles[a], profiles[b])

    def mean(group: list[str]) -> float:
        # Repeat submissions retain their weight even when profiles are shared.
        return mean_pairwise([profiles[f] for f in group]) if profiles else 0.0

    baseline_distances = [
        {"formula": f, "distance": distance(f, baseline)}
        for f in formulas
        if baseline is not None
    ]

    def compare_to_library(formula: str) -> dict[str, Any]:
        scores = {
            record.formula_id: distance(formula, record.formula)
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
            mean([*formulas, *references]) if formulas and library else None
        ),
        "mean_pairwise_distance": mean(formulas),
        "mean_pairwise_distance_with_baseline": (
            mean([*formulas, baseline]) if baseline is not None else None
        ),
        "pairwise_distances": [
            {"formula_a": a, "formula_b": b, "distance": distance(a, b)}
            for a, b in combinations(formulas, 2)
        ],
        "baseline_distances": baseline_distances,
        "farthest_from_baseline": max(
            baseline_distances, key=itemgetter("distance"), default=None
        ),
    }
