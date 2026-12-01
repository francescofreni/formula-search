"""causalforge: identification formulas for causal effects in fully observed DAGs.

For a query ``P(Y=y | do(T=t))`` the library generates the formulas of five
identification procedures -- the g-formula (Robins, 1986), classical back-door
adjustment (Pearl, 1995), complete adjustment (Shpitser et al., 2010; Perković
et al., 2018), front-door adjustment (Pearl, 1995) and the ID algorithm over
latent projections (Shpitser & Pearl, 2006) -- each tagged with its derivation
and references. See :func:`identify`.
"""

from .adjustment import (
    analyze_adjustment,
    causal_nodes,
    eligible_adjustment_covariates,
    enumerate_adjustment_sets,
    forbidden_set,
    non_causal_paths,
    proper_backdoor_graph,
    satisfies_adjustment,
    satisfies_adjustment_by_paths,
)
from .admg import ADMG, latent_projection, projection_by_paths
from .api import PROCEDURE_RUNNERS, identify
from .backdoor import (
    adjustment_expression,
    analyze_backdoor,
    backdoor_paths,
    eligible_covariates,
    enumerate_backdoor_sets,
    satisfies_backdoor,
    satisfies_backdoor_by_paths,
)
from .exceptions import (
    CausalForgeError,
    CycleError,
    EnumerationLimitError,
    GraphError,
    InvalidQueryError,
    PositivityError,
    ValidationError,
)
from .expressions import Expr, Prob, Product, Ratio, Sum, equivalent, formula_id, normalize, render, simplify
from .frontdoor import (
    analyze_frontdoor,
    eligible_mediators,
    enumerate_frontdoor_sets,
    frontdoor_conditions,
    frontdoor_conditions_by_paths,
    frontdoor_expression,
    satisfies_frontdoor,
)
from .g_formula import derive_g_formula, g_formula_expression
from .graph import DAG, as_dag
from .id_algorithm import HedgeError, id_algorithm, identify_effect
from .id_projection import analyze_id_projections
from .references import (
    PEARL_1995,
    PERKOVIC_2018,
    PROCEDURES,
    ROBINS_1986,
    SHPITSER_PEARL_2006,
    SHPITSER_VANDERWEELE_ROBINS_2010,
    Procedure,
    Reference,
)
from .registry import Derivation, FormulaRecord, FormulaRegistry, Query

__version__ = "0.2.0"

__all__ = [
    "identify",
    "PROCEDURE_RUNNERS",
    "DAG",
    "as_dag",
    "ADMG",
    "latent_projection",
    "projection_by_paths",
    "Expr",
    "Prob",
    "Product",
    "Sum",
    "Ratio",
    "normalize",
    "simplify",
    "equivalent",
    "formula_id",
    "render",
    "g_formula_expression",
    "derive_g_formula",
    "adjustment_expression",
    "analyze_backdoor",
    "backdoor_paths",
    "eligible_covariates",
    "enumerate_backdoor_sets",
    "satisfies_backdoor",
    "satisfies_backdoor_by_paths",
    "analyze_adjustment",
    "causal_nodes",
    "forbidden_set",
    "proper_backdoor_graph",
    "eligible_adjustment_covariates",
    "enumerate_adjustment_sets",
    "non_causal_paths",
    "satisfies_adjustment",
    "satisfies_adjustment_by_paths",
    "analyze_frontdoor",
    "eligible_mediators",
    "enumerate_frontdoor_sets",
    "frontdoor_conditions",
    "frontdoor_conditions_by_paths",
    "frontdoor_expression",
    "satisfies_frontdoor",
    "HedgeError",
    "id_algorithm",
    "identify_effect",
    "analyze_id_projections",
    "Derivation",
    "FormulaRecord",
    "FormulaRegistry",
    "Query",
    "Procedure",
    "Reference",
    "PROCEDURES",
    "ROBINS_1986",
    "PEARL_1995",
    "SHPITSER_VANDERWEELE_ROBINS_2010",
    "PERKOVIC_2018",
    "SHPITSER_PEARL_2006",
    "CausalForgeError",
    "GraphError",
    "CycleError",
    "InvalidQueryError",
    "EnumerationLimitError",
    "ValidationError",
    "PositivityError",
]
