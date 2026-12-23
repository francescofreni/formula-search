"""Entry points: every valid formula of degree at most ``k`` for a query."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import TypeAlias

from id_formulas.admg import ADMG
from id_formulas.expressions import Expr

from discovery.dag import Dag
from linear_id.dictionary import factorization_terms, library_terms, unique
from linear_id.evaluation import EvaluationSpace, solve_by_evaluation
from linear_id.factored import p_degree
from linear_id.latent import latent_model
from linear_id.model import DiscreteModel
from linear_id.oracle import Verdict
from linear_id.oracle import is_valid as _is_valid
from linear_id.solve import IdentificationSpace, solve
from linear_id.span import SpanSolution, span_solve
from linear_id.states import sufficient_states
from linear_id.system import build_system

METHODS = ("coefficients", "evaluation")

Graph: TypeAlias = Dag | ADMG


def _model(
    graph: Graph,
    cards: Mapping[str, int] | None,
    latent_states: int | None,
    sufficient: int,
    allow_small_latents: bool,
) -> DiscreteModel:
    """Return the model of a DAG, or of the clique DAG of an ADMG.

    An ADMG's latents get ``latent_states`` states, by default
    ``sufficient``, a number that decides validity for the formulas at hand
    (see :mod:`linear_id.latent` and :mod:`linear_id.states`).
    """
    if isinstance(graph, Dag):
        if latent_states is not None:
            raise ValueError("latent_states applies only to an ADMG.")
        return DiscreteModel(graph, cards)
    states = sufficient if latent_states is None else latent_states
    if states < sufficient and not allow_small_latents:
        raise ValueError(
            f"{states} latent states may accept formulas that are invalid "
            f"for larger latents; {sufficient} states decide validity. "
            "Pass allow_small_latents=True to accept this."
        )
    return latent_model(graph, cards, states)


def _solve(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    k: int,
    y: int,
    t: int,
    method: str,
    symmetry: bool,
    seed: int,
) -> IdentificationSpace | EvaluationSpace:
    if method == "coefficients":
        if symmetry:
            raise ValueError(
                "The symmetry reduction needs method='evaluation'."
            )
        return solve(build_system(model, treatment, outcome, y, t, k))
    if method == "evaluation":
        return solve_by_evaluation(
            model, treatment, outcome, y, t, k, symmetry=symmetry, seed=seed
        )
    raise ValueError(f"Unknown method {method!r}; use one of {METHODS}.")


def identification_formulas(
    dag: Graph,
    treatment: str,
    outcome: str,
    k: int,
    y: int,
    t: int,
    cards: Mapping[str, int] | None = None,
    method: str = "coefficients",
    symmetry: bool = False,
    seed: int = 0,
    latent_states: int | None = None,
    allow_small_latents: bool = False,
) -> IdentificationSpace | EvaluationSpace:
    """Return every valid formula for ``P(Y=y | do(T=t))`` of degree ``<= k``.

    :param dag: The causal DAG over the observed variables, or an ADMG over
        them, realized with one latent per maximal bidirected clique (see
        :mod:`linear_id.latent`). The model of the result records the
        latents and their states.
    :param treatment: ``T``.
    :param outcome: ``Y``.
    :param k: The degree bound on numerator and denominator.
    :param y: The outcome state.
    :param t: The treatment state.
    :param cards: Number of states of each variable; binary by default.
    :param method: ``"coefficients"`` matches coefficients in the CPT
        parameters exactly. ``"evaluation"`` imposes the identity at random
        points modulo primes and checks the lifted result at fresh points
        (see :mod:`linear_id.evaluation`); its formulas are degree-``k``
        forms in all of ``p_1, ..., p_N``.
    :param symmetry: With ``"evaluation"``, return only the formulas
        invariant under relabeling states (see
        :mod:`linear_id.homogeneous`).
    :param seed: Seed of the random points for ``"evaluation"``.
    :param latent_states: For an ADMG, the states of every latent;
        ``k + 1`` (at least two) by default, which makes the result hold for
        latents of any state space.
    :param allow_small_latents: Accept ``latent_states < k + 1``. The
        result then holds only for latents with that many states.
    :raises ValueError: If the query or the options are not well formed.
    """
    model = _model(
        dag, cards, latent_states, max(2, k + 1), allow_small_latents
    )
    return _solve(model, treatment, outcome, k, y, t, method, symmetry, seed)


def identification_formulas_all(
    dag: Graph,
    treatment: str,
    outcome: str,
    k: int,
    cards: Mapping[str, int] | None = None,
    method: str = "coefficients",
    symmetry: bool = False,
    seed: int = 0,
    latent_states: int | None = None,
    allow_small_latents: bool = False,
) -> dict[tuple[int, int], IdentificationSpace | EvaluationSpace]:
    """Return :func:`identification_formulas` for every ``(y, t)``."""
    model = _model(
        dag, cards, latent_states, max(2, k + 1), allow_small_latents
    )
    return {
        (y, t): _solve(
            model, treatment, outcome, k, y, t, method, symmetry, seed
        )
        for y in range(model.cards[outcome])
        for t in range(model.cards[treatment])
    }


def is_valid(
    dag: Graph,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    formula: Expr,
    cards: Mapping[str, int] | None = None,
    error: float = 2.0**-64,
    seed: int = 0,
    latent_states: int | None = None,
    allow_small_latents: bool = False,
) -> Verdict:
    """Decide whether ``formula`` identifies ``P(Y=y | do(T=t))``.

    See :mod:`linear_id.oracle`. A rejection carries an exact witness; an
    acceptance is wrong with probability at most ``error``. On an ADMG the
    latents get, by default, enough states for an acceptance to hold for
    latents of any state space (:func:`linear_id.states.sufficient_states`).
    """
    sufficient = 2
    if isinstance(dag, ADMG):
        observed = latent_model(dag, cards)
        sufficient = sufficient_states(
            p_degree(formula, observed), dag, treatment, outcome, cards
        )
    model = _model(dag, cards, latent_states, sufficient, allow_small_latents)
    return _is_valid(
        model, treatment, outcome, y, t, formula, error=error, seed=seed
    )


def representatives(
    dag: Dag,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    terms: Sequence[Expr] | None = None,
    cards: Mapping[str, int] | None = None,
    s_max: int = 2,
    c_max: int = 3,
    max_terms: int = 5000,
    library: bool = True,
    seed: int = 0,
) -> SpanSolution:
    """Return every valid combination of a dictionary of terms.

    The dictionary is ``terms`` plus, when ``library`` is set, the library
    formulas, plus the factorization terms with ``|S| <= s_max`` and
    ``|C_V| <= c_max``, deduplicated and cut at ``max_terms``. Every valid
    formula is ``F_g + h / E`` (``characterize``); this returns the ones
    in the span of the dictionary.
    """
    model = DiscreteModel(dag, cards)
    pool: list[Expr] = list(terms or [])
    if library:
        pool += library_terms(dag, treatment, outcome)
    if s_max >= 0:
        found, _ = factorization_terms(
            model.nodes, treatment, outcome, s_max, c_max, max_terms
        )
        pool += found
    dictionary = unique(pool)[:max_terms]
    return span_solve(model, treatment, outcome, y, t, dictionary, seed=seed)
