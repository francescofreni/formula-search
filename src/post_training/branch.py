"""A TRL tool environment for selecting actual bounded DP derivation branches."""

from __future__ import annotations

from itertools import product
from typing import TYPE_CHECKING, Any

from formula_search.derivation import (
    Derivation,
    Rule,
    _Search,
    _transport,
    rules,
)
from formula_search.docalculus import Query, equivalent_queries
from formula_search.evaluator import Task
from formula_search.graph import ADMG

if TYPE_CHECKING:
    from .causal import CausalReward

BRANCH_GOAL = (
    "Find diverse, useful formulas that identify the target effect on this "
    "graph using only observational probabilities. We compare your formula "
    "with each known formula for this task. Starting from the given graph, "
    "we add directed edges one at a time in random order. For each sequence, keep "
    "the graphs where at least one of the two formulas still identifies "
    "the effect. The score is the fraction of those graphs where exactly "
    "one does. We average that score over many sequences. Your reward is "
    "the smallest of these averages across the known formulas. A duplicate "
    "earns zero."
)


BRANCH_EVAL_GOAL = (
    "Find diverse, useful formulas that identify the target effect on this "
    "graph using only observational probabilities. We score the collection "
    "of distinct valid formulas you return. For each pair, start with this "
    "graph and add directed edges one at a time in random order. Among the graphs "
    "where at least one formula still identifies the effect, take the "
    "fraction where exactly one does. Average over many sequences, then "
    "average across all pairs. Fewer than two distinct formulas score zero."
)


def branch_prompt(task: Task, *, tool: bool, goal: str = BRANCH_GOAL) -> str:
    action = (
        "Call choose with one offered index per turn."
        if tool
        else "Respond with one offered index per turn."
    )
    return f"{goal}\nAll variables are observed.\nGraph: {task.graph}\nTarget: {task.target}\n{action}"


class BranchEnvironment:
    """Each rollout chooses a rule and subproblem costs, proofs, and transport."""

    formula: str | None
    candidates: list[Derivation]
    selected: list[Derivation]

    def __init__(self, archive: CausalReward | None = None) -> None:
        self._archive = archive

    def reset(
        self,
        graph: str,
        treatment: str,
        outcome: str,
        max_cost: int,
        baselines: list[str] | None = None,
        **kwargs: Any,
    ) -> str:
        self.task = Task(graph, treatment, outcome)
        self.graph = ADMG.parse_dag(graph)
        self.search = _Search(self.graph)
        self.formula = None
        self.phase = "rule"
        self.branches: list[
            tuple[
                Query,
                tuple[Query, ...],
                Rule,
                tuple[Query, ...],
                tuple[int, ...],
            ]
        ] = []
        if type(max_cost) is not int or max_cost < 0:
            raise ValueError("Training max_cost must be a nonnegative integer")
        for member, path in equivalent_queries(
            self.graph, self.task.query
        ).items():
            if not member.treatments:
                self.branches.append((member, path, "base", (), ()))
            for rule, premises in rules(self.graph, member):
                for costs in product(range(max_cost), repeat=len(premises)):
                    if 1 + sum(costs) <= max_cost:
                        self.branches.append(
                            (member, path, rule, premises, costs)
                        )
        labels = [
            f"{rule} at {member}; "
            + ", ".join(
                f"{p} cost {c}" for p, c in zip(premises, costs, strict=True)
            )
            for member, _, rule, premises, costs in self.branches
        ]
        menu = self._offer(labels)
        if baselines is None:
            return menu  # Graph generation measures the raw menu length.
        key = Task(str(self.graph), treatment, outcome)
        attempts = 0
        discoveries: set[str] = set()
        if self._archive is not None:
            attempts = self._archive.attempts[key]
            discoveries = self._archive.known.get(key, set()).difference(
                baselines
            )
        return "\n" + "\n".join(
            [
                "Baseline formulas:",
                *baselines,
                f"Completed attempts on this task: {attempts}",
                "Formulas discovered beyond the baselines:",
                *(sorted(discoveries) or ["None"]),
                f"Current attempt: starting a derivation (maximum cost {max_cost}).",
                "Decision: choose a rule and its premise costs.",
                menu.lstrip("\n"),
            ]
        )

    def _offer(self, labels: list[str]) -> str:
        self.count = len(labels)
        if not labels:
            self.phase = "done"
            return "Dead end. Finish this rollout."
        return "\n" + "\n".join(f"{i}: {s}" for i, s in enumerate(labels))

    def choose(self, index: int) -> str:
        """Select an offered derivation option.

        Args:
            index: The integer shown beside the chosen option.
        """
        if self.phase == "done":
            return "Finished."
        if type(index) is not int or not 0 <= index < self.count:
            return "Invalid index. Choose an index from the last observation."
        if self.phase == "rule":
            self.member, self.path, self.rule, premises, costs = self.branches[
                index
            ]
            self.pending = list(zip(premises, costs, strict=True))
            self.selected = []
        elif self.phase == "premise":
            self.selected.append(self.candidates[index])
        else:
            proof = self.candidates[index]
            if not proof.verify(self.graph):
                raise RuntimeError("DP produced an invalid proof")
            self.formula = proof.formula
            self.phase = "done"
            return "Finished: " + self.formula
        if self.pending:
            self.phase = "premise"
            query, cost = self.pending.pop(0)
            self.candidates = self.search.layer(query, cost)
            decision = (
                f"Choose a formula for premise {len(self.selected) + 1} "
                f"of {len(self.selected) + 1 + len(self.pending)}: "
                f"{query} (cost {cost})."
            )
        else:
            self.phase = "transport"
            direct = Derivation(self.member, self.rule, tuple(self.selected))
            self.candidates = list(
                _transport(direct, self.task.query, self.path)
            )
            decision = f"Choose a final formula for {self.task.target}."
        menu = self._offer([proof.formula for proof in self.candidates])
        return "\n".join(
            [
                f"Selected rule: {self.rule} at {self.member}",
                "Premises selected so far:",
                *(
                    [f"{p.query} = {p.formula}" for p in self.selected]
                    or ["None"]
                ),
                decision,
                menu.lstrip("\n"),
            ]
        )
