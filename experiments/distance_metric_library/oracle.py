"""Validity tables over every subgraph of a small optional-edge family.

A table maps a bit mask over the optional edges to one verdict per formula.
Two oracles fill it:

* HiProF, the verifier that the distance estimator calls, and
* an independent discrete check: each bidirected edge becomes a latent
  common parent, random strictly positive Bayesian networks are drawn on
  the resulting DAG, and the formula must reproduce ``P(y | do(t))`` for
  every value of ``t`` and ``y`` in every network.
"""

from __future__ import annotations

import random
from collections.abc import Sequence
from itertools import product

from hiprof import HPFalsifier
from id_formulas import DAG
from id_formulas.expressions import Expr
from id_formulas.numeric import CausalBayesNet, evaluate

from formula_search.graph import ADMG

Table = dict[int, tuple[bool, ...]]


def subgraph(graph: str, edges: Sequence[str], mask: int) -> str:
    """The base graph plus the optional edges selected by ``mask``."""
    chosen = (edge for i, edge in enumerate(edges) if mask >> i & 1)
    return "; ".join((graph, *chosen))


def hiprof_table(
    graph: str,
    target: str,
    formulas: Sequence[str],
    edges: Sequence[str],
    target_bound: float,
    seed: int = 0,
) -> Table:
    """HiProF verdicts on all ``2^m`` subgraphs, with a seeded global RNG."""
    state = random.getstate()
    try:
        random.seed(f"{seed}:oracle")
        table = {}
        for mask in range(1 << len(edges)):
            falsifier = HPFalsifier(subgraph(graph, edges, mask))
            table[mask] = tuple(
                bool(
                    falsifier.check(target, formula, target_bound=target_bound)
                )
                for formula in formulas
            )
        return table
    finally:
        random.setstate(state)


def _latent_dag(text: str) -> DAG:
    """Replace each bidirected edge by a latent parent ``U0, U1, ...``."""
    admg = ADMG.parse(text)
    edges = list(admg.directed)
    nodes = set(admg.nodes)
    for index, pair in enumerate(sorted(sorted(p) for p in admg.bidirected)):
        latent = f"U{index}"
        if latent in admg.nodes:
            raise ValueError(f"Latent name {latent} is already a variable")
        edges += [(latent, pair[0]), (latent, pair[1])]
        nodes.add(latent)
    return DAG(edges, nodes=nodes)


def discrete_table(
    graph: str,
    treatment: str,
    outcome: str,
    formulas: Sequence[Expr],
    edges: Sequence[str],
    models: int = 5,
    seed: int = 0,
    tolerance: float = 1e-9,
) -> Table:
    """Exact discrete verdicts on all ``2^m`` subgraphs.

    A formula is valid on a subgraph when it matches the interventional
    distribution in all ``models`` random binary networks. A match in a
    random positive model is necessary for validity; agreement across
    several models is strong evidence of it, not a proof.
    """
    table = {}
    for mask in range(1 << len(edges)):
        dag = _latent_dag(subgraph(graph, edges, mask))
        verdicts = [True] * len(formulas)
        for index in range(models):
            net = CausalBayesNet.random(dag, 2, seed=hash((seed, mask, index)))
            joint = net.joint()
            for t in net.domains[treatment]:
                truth = net.interventional(treatment, t, outcome)
                for (i, formula), y in product(
                    enumerate(formulas), net.domains[outcome]
                ):
                    if verdicts[i]:
                        value = evaluate(
                            formula, joint, {treatment: t, outcome: y}
                        )
                        verdicts[i] = abs(value - truth[y]) <= tolerance
        table[mask] = tuple(verdicts)
    return table


def agreement(first: Table, second: Table) -> list[tuple[int, int]]:
    """The ``(mask, formula)`` cells where two tables disagree."""
    return [
        (mask, i)
        for mask in sorted(first)
        for i, (a, b) in enumerate(zip(first[mask], second[mask], strict=True))
        if a != b
    ]
