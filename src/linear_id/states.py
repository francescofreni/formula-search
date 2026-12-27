"""How many latent states decide the validity of a formula on an ADMG.

``lem:cardinality`` of the paper gives a formula of degree ``k`` in ``p``
latents with ``k + 1`` states. When ID identifies the effect, a bound that
does not depend on the formula is available (Appendix A of the paper):

* The Zariski closure of the attainable ``(p, theta)`` has dimension at most
  ``n(G)``, the sum over the intrinsic sets ``S`` of the number of free
  entries of the head of ``S`` given its tail (:func:`nested_dimension`).
* If the Jacobian of ``eta -> (p, theta)`` has rank ``n(G)`` with ``r``
  latent states (:func:`model_rank`), then ``r`` states decide the validity
  of every formula, for latents of any state space.
* ``N + 1`` latent states always decide it, for ``N`` cells of ``p``.

The rank is taken at a random point modulo a prime and along random tangent
directions. Both can only lower it, so a rank of ``n(G)`` is an exact
certificate.
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from functools import lru_cache

import numpy as np
from flint import nmod_mat
from id_formulas.admg import ADMG
from id_formulas.id_algorithm import HedgeError, identify_effect
from id_formulas.nested_fixing import CADMG

from linear_id.factored import small_primes
from linear_id.latent import latent_model

#: The largest table, over all tangent directions, that the search for a
#: small number of latent states builds; beyond it the bound is ``N + 1``.
MAX_RANK_CELLS = 10**7


def intrinsic_sets(graph: ADMG) -> frozenset[frozenset[str]]:
    """Return the districts of the graphs reachable from ``graph`` by
    fixing."""
    start = CADMG.from_admg(graph)
    seen = {start.random}
    stack = [start]
    found: set[frozenset[str]] = set()
    while stack:
        current = stack.pop()
        found.update(current.districts())
        for v in sorted(current.random):
            rest = current.random - {v}
            if rest and rest not in seen and current.fixable(v):
                seen.add(rest)
                stack.append(current.fix(v))
    return frozenset(found)


def nested_dimension(
    graph: ADMG, cards: Mapping[str, int] | None = None
) -> int:
    """Return ``n(G)``: the sum over the intrinsic sets ``S`` of
    ``prod_{v in H} (|X_v| - 1) * prod_{v in pa(S)} |X_v|``, where the head
    ``H`` holds the vertices of ``S`` without a child in ``S``. Variables
    are binary unless ``cards`` says otherwise."""
    states = {v: (cards or {}).get(v, 2) for v in graph.nodes}
    total = 0
    for s in intrinsic_sets(graph):
        head = [v for v in s if not graph.children(v) & s]
        tail = frozenset().union(*(graph.parents(v) for v in s))
        total += math.prod(states[v] - 1 for v in head) * math.prod(
            states[v] for v in tail
        )
    return total


def _cells(graph: ADMG, cards: Mapping[str, int] | None, r: int) -> int:
    model = latent_model(graph, cards, r)
    return math.prod(model.cards[v] for v in model.variables)


def model_rank(
    graph: ADMG,
    treatment: str,
    outcome: str,
    cards: Mapping[str, int] | None = None,
    latent_states: int = 2,
    y: int = 1,
    t: int = 1,
    seed: int = 0,
) -> int:
    """Return a lower bound on the generic rank of the Jacobian of
    ``eta -> (p, theta)``, equal to it with high probability.

    The derivatives are taken along random directions that keep every CPT
    row summing to one, at a random point modulo a prime.
    """
    model = latent_model(graph, cards, latent_states)
    prime = small_primes(1)[0]
    rng = np.random.default_rng(seed)
    names = model.variables
    shape = [model.cards[v] for v in names]
    size = math.prod(model.cards[v] for v in model.nodes)
    # The rank is at most size - 1, or size with theta.
    count = size + 1

    def push(skip: str | None) -> np.ndarray:
        """The derivatives of the product of the tables, with the latents
        summed out."""
        value = np.ones([1] * len(names), dtype=np.int64)
        tangent = np.zeros([1] * (1 + len(names)), dtype=np.int64)
        for v in names:
            if v == skip:
                continue
            a, d = tables[v]
            tangent = (tangent * a % prime + value * d % prime) % prime
            value = value * a % prime
        full = np.broadcast_to(tangent, [count, *shape])
        latent = tuple(1 + names.index(u) for u in model.latent)
        return np.asarray(full.sum(axis=latent) % prime)

    tables = {}
    for v in names:
        axes = [*model.parents[v], v]
        sizes = [model.cards[u] for u in axes]
        a = rng.integers(0, prime, sizes)
        d = rng.integers(0, prime, [count, *sizes])
        a[..., 0] = (1 - a[..., 1:].sum(axis=-1)) % prime
        d[..., 0] = -d[..., 1:].sum(axis=-1) % prime
        order = sorted(range(len(axes)), key=lambda i: names.index(axes[i]))
        wide = [model.cards[u] if u in axes else 1 for u in names]
        tables[v] = (
            a.transpose(order).reshape(wide),
            d.transpose([0, *(1 + i for i in order)]).reshape([count, *wide]),
        )
    joint = push(None)
    kept = [v for v in names if v not in model.latent]
    index: list[int | slice] = [slice(None)] * (1 + len(kept))
    index[1 + kept.index(treatment)] = t
    index[1 + kept.index(outcome)] = y
    theta = push(treatment)[tuple(index)].reshape(count, -1).sum(axis=1)
    rows = np.column_stack([joint.reshape(count, -1), theta % prime])
    flat = [int(v) for v in rows.ravel()]
    return int(nmod_mat(rows.shape[0], rows.shape[1], flat, prime).rank())


def _identified(graph: ADMG, treatment: str, outcome: str) -> bool:
    try:
        identify_effect(treatment, outcome, graph, graph.topological_order)
    except HedgeError:
        return False
    return True


@lru_cache(maxsize=None)
def _deciding(
    graph: ADMG, treatment: str, outcome: str, cards: tuple[int, ...]
) -> int | None:
    if not _identified(graph, treatment, outcome):
        return None
    if not graph.bidirected:
        return 1
    named = dict(zip(graph.nodes, cards, strict=True))
    size = math.prod(cards)
    if (size + 1) * _cells(graph, named, 2) > MAX_RANK_CELLS:
        return size + 1
    dimension = nested_dimension(graph, named)
    for r in range(2, size + 1):
        if (size + 1) * _cells(graph, named, r) > MAX_RANK_CELLS:
            break
        if model_rank(graph, treatment, outcome, named, r) == dimension:
            return r
    return size + 1


def deciding_states(
    graph: ADMG,
    treatment: str,
    outcome: str,
    cards: Mapping[str, int] | None = None,
) -> int | None:
    """Return latent states that decide the validity of every formula for
    the effect on ``graph``, or ``None`` if ID does not identify it.

    This is the smallest ``r >= 2`` whose :func:`model_rank` is
    :func:`nested_dimension`, or ``N + 1`` if the search finds none, and 1
    for a graph without bidirected edges.
    """
    return _deciding(
        graph,
        treatment,
        outcome,
        tuple((cards or {}).get(v, 2) for v in graph.nodes),
    )


def sufficient_states(
    degree: int,
    graph: ADMG,
    treatment: str,
    outcome: str,
    cards: Mapping[str, int] | None = None,
) -> int:
    """Return latent states (at least two) that decide the validity of a
    formula of the given degree in ``p``: the smaller of ``degree + 1`` and
    :func:`deciding_states`."""
    if degree <= 1:
        return 2
    bound = deciding_states(graph, treatment, outcome, cards)
    return degree + 1 if bound is None else max(2, min(degree + 1, bound))
