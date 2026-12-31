"""Timing of the linear system representation as the DAG grows."""

import itertools
import resource
import sys

from discovery.dag import Dag


def graph(kind: str, d: int) -> Dag:
    """Return the DAG of one kind with ``d`` variables."""
    middle = [f"V{i}" for i in range(d - 2)]
    if kind == "complete":
        order = middle + ["T", "Y"]
        edges = [(a, b) for i, a in enumerate(order) for b in order[i + 1 :]]
    elif kind == "chain":
        order = ["T"] + middle + ["Y"]
        edges = list(itertools.pairwise(order))
    else:
        raise ValueError(f"Unknown graph kind {kind!r}.")
    return Dag.build(order, edges)


def peak_mb() -> float:
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / (1024**2 if sys.platform == "darwin" else 1024)
