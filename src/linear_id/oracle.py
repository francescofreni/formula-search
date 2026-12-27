"""Exact validity test for a single factored formula.

``F`` is valid for ``G`` when ``F(p_G(eta)) = theta(eta)`` for every
``eta``, a polynomial identity after clearing denominators. Its numerator
has degree at most ``D`` (see :func:`linear_id.factored.mismatch_degree`).

1. Screen modulo a prime at a few random points. A mismatch at an integer
   point where no denominator vanishes is an exact counterexample, which is
   confirmed in rational arithmetic.
2. Otherwise evaluate exactly at random integer points in ``[1, 2^b]``. By
   the Schwartz-Zippel lemma a nonzero numerator vanishes at such a point
   with probability at most ``D / 2^b``; enough points push the probability
   of a false acceptance below ``error``.

A formula whose denominator vanishes at every point tried is reported as
not admissible.
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass

from id_formulas.expressions import Expr

from linear_id.factored import (
    mismatch_degree,
    model_batch,
    model_batch_at,
    small_primes,
)
from linear_id.model import DiscreteModel


@dataclass(frozen=True)
class Verdict:
    """The outcome of :func:`is_valid`.

    :param valid: Whether ``F(p_G) = theta`` was accepted.
    :param admissible: Whether some point had a nonzero denominator.
    :param degree: The degree bound ``D`` used.
    :param error: Bound on the probability that ``valid`` is a false
        acceptance; zero for a rejection, which is exact.
    :param points: Exact points evaluated.
    :param witness: Free CPT values (integers, in parameter order) at which
        the identity fails exactly; ``None`` when valid.
    """

    valid: bool
    admissible: bool
    degree: int
    error: float
    points: int
    witness: tuple[int, ...] | None


def is_valid(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    formula: Expr,
    error: float = 2.0**-64,
    seed: int = 0,
    screen: int = 8,
) -> Verdict:
    """Decide whether ``formula`` identifies ``P(Y=y | do(T=t))``.

    :param error: Target bound on the probability of a false acceptance.
    :param seed: Seed of the random points.
    :param screen: Points of the modular screen.
    """
    rng = random.Random(seed)
    fixed = {treatment: t, outcome: y}
    D = mismatch_degree(formula, model)
    bits = max(32, D.bit_length() + 16)
    modulus = small_primes(1)[0]
    batch = model_batch(model, treatment, outcome, y, t, screen, rng, modulus)
    values, ok = batch.points.evaluate(formula, fixed)
    for i in range(screen):
        if ok[i] and values[i] != batch.theta[i]:
            witness = batch.eta[i]
            if _differs_exactly(
                model, treatment, outcome, y, t, formula, witness
            ):
                return Verdict(False, True, D, 0.0, 1, witness)
    per_point = D / 2.0**bits
    needed = max(2, math.ceil(math.log(error) / math.log(per_point)))
    accepted = 0
    tried = 0
    while accepted < needed and tried < needed + 16:
        tried += 1
        exact = model_batch(
            model, treatment, outcome, y, t, 1, rng, None, bits=bits
        )
        value, fine = exact.points.evaluate(formula, fixed)
        if not fine[0]:
            continue
        if value[0] != exact.theta[0]:
            return Verdict(False, True, D, 0.0, tried, exact.eta[0])
        accepted += 1
    if accepted == 0:
        return Verdict(False, False, D, 0.0, tried, None)
    if accepted < needed:
        raise RuntimeError("Too many points with a vanishing denominator.")
    return Verdict(True, True, D, per_point**accepted, tried, None)


def _differs_exactly(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    formula: Expr,
    eta: tuple[int, ...],
) -> bool:
    """Evaluate exactly at the integer point ``eta``."""
    point = model_batch_at(model, treatment, outcome, y, t, [eta], None)
    value, ok = point.points.evaluate(formula, {treatment: t, outcome: y})
    return bool(ok[0]) and value[0] != point.theta[0]
