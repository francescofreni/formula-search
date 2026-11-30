"""A TRL tool environment for selecting actual bounded DP derivation branches."""

from __future__ import annotations

from itertools import product
from typing import Any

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


class BranchEnvironment:
    """Each rollout chooses a rule and subproblem costs, proofs, and transport."""

    formula: str | None
    candidates: list[Derivation]
    selected: list[Derivation]

    def reset(
        self,
        graph: str,
        treatment: str,
        outcome: str,
        max_cost: int,
        **kwargs: Any,
    ) -> str:
        self.task = Task(graph, treatment, outcome)
        self.graph = ADMG.parse(graph)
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
        return self._offer(labels)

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
        else:
            self.phase = "transport"
            direct = Derivation(self.member, self.rule, tuple(self.selected))
            self.candidates = list(
                _transport(direct, self.task.query, self.path)
            )
        return self._offer([proof.formula for proof in self.candidates])
