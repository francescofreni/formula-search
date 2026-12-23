"""ADMGs realized as DAGs with one latent per maximal bidirected clique.

A bidirected edge ``a <-> b`` stands for a hidden common cause. Every
causal DAG with latent variables whose latent projection is the ADMG ``G``
is, over the observed variables and under every intervention on them,
reproduced by the DAG that adds one exogenous latent parent for each
maximal clique of the bidirected part of ``G`` (Evans, 2016, Section 3.2;
the interventional part is proved in Appendix A of the paper). A clique of
one node needs no latent, since a latent with one child can be absorbed
into that child's mechanism.

Each latent gets ``r`` states. A formula ``A / B`` with ``A`` and ``B`` of
degree at most ``k`` in ``p`` is valid with ``r = k + 1`` states exactly
when it is valid for latents of any state space, so ``r >= k + 1`` decides
validity for the ADMG (Appendix A of the paper). For an identified effect,
:mod:`linear_id.states` gives a number of states that does not depend on the
formula and is usually smaller.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass

from id_formulas.admg import ADMG

from discovery.dag import Dag
from linear_id.model import DiscreteModel


@dataclass(frozen=True)
class Realization:
    """The DAG that realizes an ADMG.

    :param dag: The DAG over the observed variables and the latents.
    :param latents: The latent variables, one per clique.
    :param cliques: The children of each latent, a maximal bidirected
        clique of at least two nodes, in the order of ``latents``.
    """

    dag: Dag
    latents: tuple[str, ...]
    cliques: tuple[tuple[str, ...], ...]


def bidirected_cliques(admg: ADMG) -> tuple[tuple[str, ...], ...]:
    """Return the maximal cliques of the bidirected part with two or more
    nodes, each sorted, in sorted order (Bron-Kerbosch with pivoting)."""
    found: list[tuple[str, ...]] = []

    def extend(clique: set[str], candidates: set[str], done: set[str]) -> None:
        if not candidates and not done:
            if len(clique) >= 2:
                found.append(tuple(sorted(clique)))
            return
        pivot = max(
            candidates | done, key=lambda v: len(admg.siblings(v) & candidates)
        )
        for v in sorted(candidates - admg.siblings(pivot)):
            extend(
                clique | {v},
                candidates & admg.siblings(v),
                done & admg.siblings(v),
            )
            candidates = candidates - {v}
            done = done | {v}

    extend(set(), set(admg.nodes), set())
    return tuple(sorted(found))


def clique_dag(admg: ADMG) -> Realization:
    """Return the DAG with one latent parent per maximal bidirected clique.

    Latents are named ``U0, U1, ...`` in clique order, skipping names of
    observed variables.
    """
    cliques = bidirected_cliques(admg)
    taken = set(admg.nodes)
    latents: list[str] = []
    edges = list(admg.directed)
    number = 0
    for clique in cliques:
        while f"U{number}" in taken:
            number += 1
        latent = f"U{number}"
        taken.add(latent)
        latents.append(latent)
        edges += [(latent, child) for child in clique]
    dag = Dag.build(list(admg.nodes) + latents, edges)
    return Realization(dag, tuple(latents), cliques)


def latent_model(
    admg: ADMG,
    cards: Mapping[str, int] | None = None,
    latent_states: int = 2,
) -> DiscreteModel:
    """Return the CPT parameterization of the clique DAG of ``admg``.

    :param cards: Number of states of each observed variable; binary by
        default.
    :param latent_states: Number of states of every latent.
    :raises ValueError: If ``cards`` names a variable that is not observed,
        or ``latent_states < 2``.
    """
    if latent_states < 2:
        raise ValueError("Latent variables need at least 2 states.")
    unknown = set(cards or {}) - set(admg.nodes)
    if unknown:
        raise ValueError(f"Unknown variables in cards: {sorted(unknown)}")
    realization = clique_dag(admg)
    full = dict(cards or {})
    full.update({u: latent_states for u in realization.latents})
    return DiscreteModel(realization.dag, full, realization.latents)
