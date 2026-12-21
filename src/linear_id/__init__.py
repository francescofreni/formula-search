"""Linear system representation of degree-bounded identification formulas.

For a discrete causal DAG ``G``, treatment ``T``, outcome ``Y`` and degree
bound ``k``, every valid formula ``A(p) / B(p)`` with ``deg A, deg B <= k``
is a solution of the homogeneous system ``M (a; b) = 0`` obtained by
matching coefficients in the CPT parameters, or by evaluating it at random
points with an optional symmetry reduction. See
:func:`identification_formulas`.

For large graphs, :func:`characterize` gives every valid formula in closed
form, ``F_g + h / E`` with ``h`` in the saturated local Markov ideal;
:func:`is_valid` tests one factored formula; and :func:`representatives`
finds every valid combination of a dictionary of factored terms.

The degree-bounded solvers and :func:`is_valid` also take an ADMG, realized
with one latent per maximal bidirected clique (:mod:`linear_id.latent`).
"""

from linear_id.api import (
    identification_formulas,
    identification_formulas_all,
    is_valid,
    representatives,
)
from linear_id.characterization import ClosedForm, LocalMarkov, characterize
from linear_id.evaluation import EvaluationSpace, solve_by_evaluation
from linear_id.gap import LibraryGap, library_gap
from linear_id.homogeneous import HomogeneousBasis, homogeneous_basis
from linear_id.latent import (
    Realization,
    bidirected_cliques,
    clique_dag,
    latent_model,
)
from linear_id.model import DiscreteModel, Parameter
from linear_id.oracle import Verdict
from linear_id.solve import IdentificationSpace, RationalFormula, solve
from linear_id.span import SpanSolution, span_solve
from linear_id.system import LinearSystem, build_system

__all__ = [
    "ClosedForm",
    "DiscreteModel",
    "EvaluationSpace",
    "HomogeneousBasis",
    "IdentificationSpace",
    "LibraryGap",
    "LinearSystem",
    "LocalMarkov",
    "Parameter",
    "RationalFormula",
    "Realization",
    "SpanSolution",
    "Verdict",
    "bidirected_cliques",
    "build_system",
    "characterize",
    "clique_dag",
    "homogeneous_basis",
    "identification_formulas",
    "identification_formulas_all",
    "is_valid",
    "latent_model",
    "library_gap",
    "representatives",
    "solve",
    "solve_by_evaluation",
    "span_solve",
]
