"""Polynomial parameterization of a discrete causal DAG.

Each causal mechanism is a conditional probability table (CPT). The free
parameters ``eta`` are the CPT entries of every non-reference state, and
the reference state (state ``0``) takes the remaining mass::

    eta_i(0 | u) = 1 - sum_{x != 0} eta_i(x | u).

The observational joint probabilities ``p_G(eta)`` and the interventional
target ``theta_G(eta; y, t) = P(Y=y | do(T=t))`` are then integer
polynomials in ``eta`` (truncated factorization).

Some variables may be latent, as in the DAG that realizes an ADMG
(:mod:`linear_id.latent`). Then ``p`` is indexed by the joint states of the
observed variables only, ``p_G(eta)`` sums the latent states out, and so
does ``theta_G``. Both stay integer polynomials in ``eta``.
"""

from __future__ import annotations

import itertools
import random
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from functools import cached_property

from flint import fmpq, fmpz_mpoly, fmpz_mpoly_ctx

from discovery.dag import Dag

State = tuple[int, ...]


@dataclass(frozen=True)
class Parameter:
    """One free CPT parameter ``eta_i(state | parents)``.

    :param variable: The variable whose mechanism this entry belongs to.
    :param state: The variable's state, never the reference state ``0``.
    :param parents: The parent assignment, as ``(name, value)`` pairs in
        sorted parent order.
    """

    variable: str
    state: int
    parents: tuple[tuple[str, int], ...]

    def name(self) -> str:
        """Return a readable name, such as ``eta[Y=1|T=0,Z=1]``."""
        given = ",".join(f"{name}={value}" for name, value in self.parents)
        bar = f"|{given}" if given else ""
        return f"eta[{self.variable}={self.state}{bar}]"


def evaluate(poly: fmpz_mpoly, values: Sequence[fmpq]) -> fmpq:
    """Evaluate an integer polynomial exactly at rational values.

    :param poly: The polynomial.
    :param values: One rational value per generator of its context.
    """
    total = fmpq(0)
    for exponent, coefficient in poly.terms():
        term = fmpq(int(coefficient))
        for value, power in zip(values, exponent, strict=True):
            if power:
                term *= value**power
        total += term
    return total


def _check_names(dag: Dag, cards: Mapping[str, int], latent: set[str]) -> None:
    for kind, names in (
        ("variables in cards", set(cards)),
        ("latents", latent),
    ):
        unknown = names - set(dag.nodes)
        if unknown:
            raise ValueError(f"Unknown {kind}: {sorted(unknown)}")


class DiscreteModel:
    """The CPT parameterization of a DAG with finite variables.

    :param dag: The causal DAG over all variables, observed and latent.
    :param cards: Number of states of each variable; missing variables
        are binary. States are ``0, ..., card - 1``.
    :param latent: The latent variables. ``nodes``, ``states`` and ``p``
        refer to the observed variables only; ``variables`` and
        ``full_states`` include the latent ones.
    :raises ValueError: If a cardinality or a latent names an unknown
        variable, or a cardinality is below two.
    """

    def __init__(
        self,
        dag: Dag,
        cards: Mapping[str, int] | None = None,
        latent: Sequence[str] = (),
    ) -> None:
        cards = dict(cards or {})
        hidden = set(latent)
        _check_names(dag, cards, hidden)
        self.dag = dag
        self.variables: tuple[str, ...] = dag.nodes
        self.latent: tuple[str, ...] = tuple(
            v for v in self.variables if v in hidden
        )
        self.nodes: tuple[str, ...] = tuple(
            v for v in self.variables if v not in hidden
        )
        self.cards: dict[str, int] = {
            node: cards.get(node, 2) for node in self.variables
        }
        for node, card in self.cards.items():
            if card < 2:
                raise ValueError(f"Variable {node} needs at least 2 states.")
        self.index = {node: i for i, node in enumerate(self.nodes)}
        self.position = {node: i for i, node in enumerate(self.variables)}
        self.parents: dict[str, tuple[str, ...]] = {
            node: tuple(
                sorted(parent for parent, child in dag.edges if child == node)
            )
            for node in self.variables
        }
        self.states: tuple[State, ...] = tuple(
            itertools.product(*(range(self.cards[n]) for n in self.nodes))
        )
        parameters = []
        for node in self.variables:
            for values in self._parent_assignments(node):
                given = tuple(zip(self.parents[node], values, strict=True))
                for state in range(1, self.cards[node]):
                    parameters.append(Parameter(node, state, given))
        self.parameters: tuple[Parameter, ...] = tuple(parameters)
        self.ctx = fmpz_mpoly_ctx.get(
            tuple(f"e{i}" for i in range(len(self.parameters))), "lex"
        )
        gens = self.ctx.gens()
        self._eta: dict[tuple[str, int, State], fmpz_mpoly] = {}
        for parameter, gen in zip(self.parameters, gens, strict=True):
            values = tuple(value for _, value in parameter.parents)
            self._eta[(parameter.variable, parameter.state, values)] = gen
        one = self.ctx.from_dict({(0,) * len(self.parameters): 1})
        for node in self.variables:
            for values in self._parent_assignments(node):
                rest = sum(
                    (
                        self._eta[(node, state, values)]
                        for state in range(1, self.cards[node])
                    ),
                    self.ctx.from_dict({}),
                )
                self._eta[(node, 0, values)] = one - rest

    @cached_property
    def full_states(self) -> tuple[State, ...]:
        """Return every joint state of all variables, latent ones included.

        Built on first use: with latents it can be far larger than
        ``states``, and the factored evaluation never needs it.
        """
        return tuple(
            itertools.product(*(range(self.cards[n]) for n in self.variables))
        )

    @cached_property
    def projection(self) -> tuple[int, ...]:
        """Return the observed state index of every full joint state."""
        observed = [self.position[n] for n in self.nodes]
        index = {state: j for j, state in enumerate(self.states)}
        return tuple(
            index[tuple(state[i] for i in observed)]
            for state in self.full_states
        )

    def _parent_assignments(self, node: str) -> list[State]:
        return list(
            itertools.product(
                *(range(self.cards[parent]) for parent in self.parents[node])
            )
        )

    @property
    def size(self) -> int:
        """Return ``N``, the number of observed joint states."""
        return len(self.states)

    def cpt(self, node: str, state: State) -> fmpz_mpoly:
        """Return ``eta_node(v_node | v_pa)`` at the joint state ``state``.

        :param node: A variable.
        :param state: A full joint state of all variables, in the order of
            ``variables``.
        """
        values = tuple(
            state[self.position[parent]] for parent in self.parents[node]
        )
        return self._eta[(node, state[self.position[node]], values)]

    @cached_property
    def joint(self) -> tuple[fmpz_mpoly, ...]:
        """Return ``p_G(eta)``, one polynomial per observed joint state.

        The latent states are summed out.
        """
        joint = [self.ctx.from_dict({}) for _ in self.states]
        for state, j in zip(self.full_states, self.projection, strict=True):
            poly = self.cpt(self.variables[0], state)
            for node in self.variables[1:]:
                poly = poly * self.cpt(node, state)
            joint[j] += poly
        return tuple(joint)

    def target(
        self, treatment: str, outcome: str, y: int, t: int
    ) -> fmpz_mpoly:
        """Return ``theta_G(eta; y, t) = P(Y=y | do(T=t))``.

        This is the truncated factorization: the product of every CPT
        except the treatment's, summed over the joint states with
        ``T = t`` and ``Y = y``, latent states included.

        :raises ValueError: If the query is not well formed.
        """
        self.check_query(treatment, outcome, y, t)
        total = self.ctx.from_dict({})
        for state in self.full_states:
            if state[self.position[treatment]] != t:
                continue
            if state[self.position[outcome]] != y:
                continue
            term = self.ctx.from_dict({(0,) * len(self.parameters): 1})
            for node in self.variables:
                if node != treatment:
                    term = term * self.cpt(node, state)
            total += term
        return total

    def check_query(
        self, treatment: str, outcome: str, y: int, t: int
    ) -> None:
        """Raise ``ValueError`` unless ``(T, Y, y, t)`` is a valid query."""
        for name in (treatment, outcome):
            if name in self.latent:
                raise ValueError(f"Variable {name!r} is latent.")
            if name not in self.index:
                raise ValueError(f"Unknown variable {name!r}.")
        if treatment == outcome:
            raise ValueError("Treatment and outcome must differ.")
        if not 0 <= t < self.cards[treatment]:
            raise ValueError(f"t={t} is not a state of {treatment}.")
        if not 0 <= y < self.cards[outcome]:
            raise ValueError(f"y={y} is not a state of {outcome}.")

    def state_label(self, j: int) -> str:
        """Return the label of ``p_j``, such as ``p[T=1,Y=0,Z=1]``."""
        state = self.states[j]
        inner = ",".join(
            f"{node}={value}"
            for node, value in zip(self.nodes, state, strict=True)
        )
        return f"p[{inner}]"

    @cached_property
    def p_ctx(self) -> fmpz_mpoly_ctx:
        """Return the ring ``Z[p_1, ..., p_{N-1}]`` of formulas."""
        return fmpz_mpoly_ctx.get(
            tuple(f"p{j}" for j in range(self.size - 1)), "lex"
        )

    def marginal(self, assignment: Mapping[str, int]) -> fmpz_mpoly:
        """Return ``P(V_A = x_A)`` as a linear polynomial in ``p``.

        ``p_N`` is replaced by ``1 - p_1 - ... - p_{N-1}``.

        :param assignment: Values of the variables in ``A``.
        """
        gens = self.p_ctx.gens()
        one = self.p_ctx.from_dict({(0,) * (self.size - 1): 1})
        last = one - sum(gens, self.p_ctx.from_dict({}))
        total = self.p_ctx.from_dict({})
        for j, state in enumerate(self.states):
            if all(
                state[self.index[name]] == value
                for name, value in assignment.items()
            ):
                total += gens[j] if j < self.size - 1 else last
        return total

    def random_parameters(self, rng: random.Random) -> list[fmpq]:
        """Return strictly positive rational CPTs, as free ``eta`` values.

        Each CPT row gets weights drawn from ``1..20`` and normalized, so
        every entry, including the reference one, lies in ``(0, 1)``.
        """
        values: dict[tuple[str, int, State], fmpq] = {}
        for node in self.variables:
            for given in self._parent_assignments(node):
                weights = [rng.randint(1, 20) for _ in range(self.cards[node])]
                total = sum(weights)
                for state in range(1, self.cards[node]):
                    values[(node, state, given)] = fmpq(weights[state], total)
        return [
            values[
                (
                    parameter.variable,
                    parameter.state,
                    tuple(value for _, value in parameter.parents),
                )
            ]
            for parameter in self.parameters
        ]

    def cpt_values(
        self, eta: Sequence[fmpq]
    ) -> dict[str, dict[State, list[fmpq]]]:
        """Return the full CPTs at ``eta``, keyed by parent values.

        The layout matches ``id_formulas.numeric.CausalBayesNet.cpts``:
        ``cpts[node][parent_values] -> probabilities of states 0..card-1``.
        """
        tables: dict[str, dict[State, list[fmpq]]] = {}
        for node in self.variables:
            tables[node] = {}
            for given in self._parent_assignments(node):
                tables[node][given] = [
                    evaluate(self._eta[(node, state, given)], eta)
                    for state in range(self.cards[node])
                ]
        return tables
