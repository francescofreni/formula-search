"""Per-completion novelty against a task-specific, batch-frozen archive."""

from __future__ import annotations

import json
import random
from collections import Counter, defaultdict
from collections.abc import Iterable
from pathlib import Path
from typing import TYPE_CHECKING, Any

from distance_metric import (
    DistanceConfig,
    NoveltyConfig,
    estimate_distance,
    estimate_novelty,
)
from formula_search.evaluator import Archive, Task
from formula_search.graph import ADMG

from .rewards import extract_answer

if TYPE_CHECKING:
    from .branch import BranchEnvironment


GRAPH_FAMILY = "fully_observed_dag"


def canonical_task(graph: str, treatment: str, outcome: str) -> Task:
    return Task(str(ADMG.parse_dag(graph)), treatment, outcome)


def _answer(completion: Any) -> str | None:
    try:
        return extract_answer(completion)
    except ValueError:
        return None


def score_collection(
    row: dict[str, Any], formulas: Iterable[str | None]
) -> dict[str, Any]:
    """Score the set returned on one task, independently of arrival order."""
    task = canonical_task(row["graph"], row["treatment"], row["outcome"])
    archive = Archive(task, include_bidirected=False)
    state = random.getstate()
    try:
        random.seed(row["distance_seed"])
        # Stable representatives even when several spellings share a class.
        for formula in sorted({f for f in formulas if f is not None}):
            archive.submit(formula)
    finally:
        random.setstate(state)
    representatives = [group.formula for group in archive.classes]
    distance = 0.0
    if len(representatives) >= 2:
        distance = estimate_distance(
            DistanceConfig(
                include_bidirected=False,
                graph=task.graph,
                target=task.target,
                formulas=representatives,
                seed=row["distance_seed"],
                epsilon=row["epsilon"],
                delta=row["delta"],
            )
        ).distance
    return {
        "scored_formulas": representatives,
        "distinct_formulas": len(representatives),
        "mean_pairwise_distance": distance,
    }


class CausalReward:
    def __init__(
        self, output_dir: Path, *, returned: dict[Task, set[str]] | None = None
    ):
        self.returned = returned
        self.output = output_dir / "discoveries.jsonl"
        self.known: dict[Task, set[str]] = defaultdict(set)
        self.validity: dict[Task, Archive] = {}
        self.attempts: Counter[Task] = Counter()

    def _register(self, task: Task, refs: list[str]) -> None:
        if not refs:
            raise ValueError(
                "A causal training task requires a valid baseline"
            )
        if task not in self.validity:
            self.validity[task] = Archive(task, include_bidirected=False)
        verifier = self.validity[task]
        for ref in refs:
            if ref not in self.known[task]:
                idx = verifier.submit(ref).class_index
                if idx is None:
                    raise ValueError(
                        f"Invalid training baseline for {task}: {ref}"
                    )
                self.known[task].add(verifier.classes[idx].formula)

    def _candidate(
        self,
        task: Task,
        formula: str | None,
        eps: float,
        failure: float,
        seed: int,
    ) -> tuple[float, str | None]:
        if not formula:
            return -1.0, None
        verifier = self.validity[task]
        idx = verifier.submit(formula).class_index
        if idx is None:
            return -1.0, None
        if self.returned is not None:
            self.returned.setdefault(task, set()).add(formula)
        representative = verifier.classes[idx].formula
        if representative in self.known[task]:
            return 0.0, None
        # Distance to the nearest known class, on chains shared by all.
        novelty = estimate_novelty(
            NoveltyConfig(
                include_bidirected=False,
                graph=task.graph,
                target=task.target,
                formula=representative,
                references=sorted(self.known[task]),
                epsilon=eps,
                delta=failure,
                seed=seed,
            )
        ).novelty
        return novelty, representative

    def score(
        self,
        completions: list[Any],
        graph: list[str],
        treatment: list[str],
        outcome: list[str],
        baselines: list[list[str]],
        epsilon: list[float],
        delta: list[float],
        distance_seed: list[int],
        environments: list[BranchEnvironment] | None = None,
        **kwargs: Any,
    ) -> list[float]:
        """Score siblings against one archive snapshot, then commit discoveries."""
        proposed = (
            [e.formula for e in environments]
            if environments is not None
            else [_answer(c) for c in completions]
        )
        if len(proposed) != len(completions):
            raise ValueError("Environment and completion counts differ")
        tasks = [
            canonical_task(*fields)
            for fields in zip(graph, treatment, outcome, strict=True)
        ]
        scores = []
        additions: dict[Task, set[str]] = defaultdict(set)
        state = random.getstate()
        try:
            for task, refs, seed in zip(
                tasks, baselines, distance_seed, strict=True
            ):
                random.seed(seed)
                self._register(task, refs)
            for task, formula, eps, failure, seed in zip(
                tasks, proposed, epsilon, delta, distance_seed, strict=True
            ):
                random.seed(seed)
                score, new = self._candidate(task, formula, eps, failure, seed)
                scores.append(score)
                if new is not None:
                    additions[task].add(new)
            with self.output.open("a") as stream:
                for task, formulas in additions.items():
                    for new in sorted(formulas):
                        stream.write(
                            json.dumps({**task._asdict(), "formula": new})
                            + "\n"
                        )
                    self.known[task].update(formulas)
            self.attempts.update(tasks)
        finally:
            random.setstate(state)
        return scores


def validate_rows(
    rows: list[dict[str, Any]], mode: str, *, warmup: bool = False
) -> None:
    """Fail before GPU allocation for malformed task metadata or baselines."""
    checked = set()
    state = random.getstate()
    try:
        for r in rows:
            required = {
                "graph",
                "treatment",
                "outcome",
                "baselines",
                "epsilon",
                "delta",
                "distance_seed",
            }
            if mode == "branch" or warmup:
                required.add("max_cost")
                if not isinstance(r.get("prompt"), list):
                    raise ValueError("DP search requires chat messages")
            if missing := required - r.keys():
                raise ValueError(
                    f"Missing causal training fields: {sorted(missing)}"
                )
            if (mode == "branch" or warmup) and (
                type(r["max_cost"]) is not int or r["max_cost"] < 0
            ):
                raise ValueError("max_cost must be a nonnegative integer")
            refs = r["baselines"]
            if not isinstance(refs, list) or not refs:
                raise ValueError("Supply a nonempty baselines list")
            task = canonical_task(r["graph"], r["treatment"], r["outcome"])
            DistanceConfig(
                include_bidirected=False,
                graph=task.graph,
                target=task.target,
                formulas=(refs[0], *refs),
                seed=r["distance_seed"],
                epsilon=r["epsilon"],
                delta=r["delta"],
            )
            key = (task, tuple(refs))
            if key not in checked:
                random.seed(r["distance_seed"])
                verifier = Archive(task, include_bidirected=False)
                if any(
                    verifier.submit(ref).class_index is None for ref in refs
                ):
                    raise ValueError(f"Invalid baseline for {task}")
                checked.add(key)
    finally:
        random.setstate(state)
