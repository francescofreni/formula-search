"""Inputs for chain-Jaccard distance and novelty, with Hoeffding guarantees."""

from dataclasses import dataclass
from math import ceil, isfinite, log

from formula_search.verification import VerificationSettings


@dataclass(frozen=True)
class DistanceConfig(VerificationSettings):
    target: str
    formulas: tuple[str, ...] | list[str]
    optional_edges: tuple[str, ...] | None = None
    epsilon: float = 0.05
    delta: float = 0.01
    include_bidirected: bool = True
    topological_order: tuple[str, ...] | None = None

    def __post_init__(self) -> None:
        super().__post_init__()
        if not isinstance(self.target, str) or not self.target.strip():
            raise ValueError("target must be a nonempty string")
        if not isinstance(self.formulas, (tuple, list)):
            raise ValueError("formulas must be a tuple or list of strings")
        if len(self.formulas) < 2:
            raise ValueError("At least two formulas are required")
        if not all(isinstance(f, str) and f.strip() for f in self.formulas):
            raise ValueError("Each formula must be a nonempty string")
        object.__setattr__(self, "formulas", tuple(self.formulas))
        if self.optional_edges is not None and (
            not isinstance(self.optional_edges, tuple)
            or not all(
                isinstance(edge, str) and edge.strip()
                for edge in self.optional_edges
            )
        ):
            raise ValueError(
                "optional_edges must be None or a tuple of edge strings"
            )
        if not isinstance(self.include_bidirected, bool):
            raise ValueError("include_bidirected must be a boolean")
        if self.topological_order is not None and (
            not isinstance(self.topological_order, tuple)
            or not all(
                isinstance(node, str) for node in self.topological_order
            )
        ):
            raise ValueError(
                "topological_order must be None or a tuple of names"
            )
        for name in ("epsilon", "delta"):
            value = getattr(self, name)
            if not isfinite(value) or not 0 < value < 1:
                raise ValueError(f"{name} must lie strictly between 0 and 1")

    @property
    def n_chains(self) -> int:
        """P(|estimate - true mean chain distance| >= epsilon) <= delta."""
        return ceil(log(2 / self.delta) / (2 * self.epsilon**2))

    @property
    def n_pairs(self) -> int:
        """Number of distinct index pairs, without deduplicating entries."""
        return len(self.formulas) * (len(self.formulas) - 1) // 2


@dataclass(frozen=True)
class NoveltyConfig(VerificationSettings):
    """One formula's novelty: its distance to the nearest reference.

    The edge and sampling settings mean what they mean in
    :class:`DistanceConfig`. ``references`` are known valid formulas, such
    as a task's baselines; repeats are dropped, keeping the first. One set
    of chains serves every reference, and its size is a union bound over
    them, so with probability at least ``1 - delta`` every estimated
    distance, hence the novelty, is within ``epsilon`` of its expectation.
    """

    target: str
    formula: str
    references: tuple[str, ...] | list[str]
    optional_edges: tuple[str, ...] | None = None
    epsilon: float = 0.05
    delta: float = 0.01
    include_bidirected: bool = True
    topological_order: tuple[str, ...] | None = None

    def __post_init__(self) -> None:
        super().__post_init__()
        for name in ("target", "formula"):
            value = getattr(self, name)
            if not isinstance(value, str) or not value.strip():
                raise ValueError(f"{name} must be a nonempty string")
        if not isinstance(self.references, (tuple, list)):
            raise ValueError("references must be a tuple or list of strings")
        if not self.references:
            raise ValueError("At least one reference is required")
        if not all(isinstance(r, str) and r.strip() for r in self.references):
            raise ValueError("Each reference must be a nonempty string")
        object.__setattr__(
            self, "references", tuple(dict.fromkeys(self.references))
        )
        # The edge and sampling settings are checked as DistanceConfig's.
        self.pairwise()

    def pairwise(self) -> DistanceConfig:
        """The formula then the references, as a distance configuration."""
        return DistanceConfig(
            graph=self.graph,
            target=self.target,
            formulas=(self.formula, *self.references),
            optional_edges=self.optional_edges,
            epsilon=self.epsilon,
            delta=self.delta,
            include_bidirected=self.include_bidirected,
            topological_order=self.topological_order,
            seed=self.seed,
            target_bound=self.target_bound,
        )

    @property
    def n_chains(self) -> int:
        """P(some distance misses its expectation by epsilon) <= delta.

        Hoeffding for each reference at ``delta / len(references)``; one
        reference needs as many chains as a pair in DistanceConfig.
        """
        pairs = len(self.references)
        return ceil(log(2 * pairs / self.delta) / (2 * self.epsilon**2))
