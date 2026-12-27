"""id_formulas: identification formulas for causal effects in DAGs and ADMGs.

For a query ``P(Y=y | do(T=t))`` the library generates the formulas of nine
identification procedures -- the g-formula (Robins, 1986), classical back-door
adjustment (Pearl, 1995), complete adjustment (Shpitser et al., 2010; Perković
et al., 2018), front-door adjustment (Pearl, 1995), the ID algorithm over
latent projections (Shpitser & Pearl, 2006), the Identify algorithm (Tian &
Pearl, 2003; Huang & Valtorta, 2006), primal fixability (Tian & Pearl, 2002;
Bhattacharya et al., 2022), identification by fixing (Richardson et al., 2023)
and conditional front-door adjustment (Xu et al., 2024) -- each tagged with its
derivation and references. See :func:`identify`.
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
from .admg import ADMG, admg_projection, as_graph, latent_projection, projection_by_paths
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
from .conditional_frontdoor import (
    analyze_conditional_frontdoor,
    conditional_frontdoor_conditions,
    conditional_frontdoor_conditions_by_paths,
    conditional_frontdoor_expression,
    enumerate_conditional_frontdoor_pairs,
    satisfies_conditional_frontdoor,
)
from .exceptions import (
    IdFormulasError,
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
from .id_algorithm import HedgeError, close_extra_variables, id_algorithm, identify_effect
from .id_projection import analyze_id_projections
from .nested_fixing import CADMG, analyze_fixing, fixing_sequences, reachable
from .primal_fixability import analyze_primal, markov_pillow, primal_expression, primal_fixable
from .references import (
    BHATTACHARYA_NABI_SHPITSER_2022,
    HUANG_VALTORTA_2006,
    PEARL_1995,
    PERKOVIC_2018,
    PROCEDURES,
    RICHARDSON_EVANS_ROBINS_SHPITSER_2023,
    ROBINS_1986,
    SHPITSER_PEARL_2006,
    SHPITSER_VANDERWEELE_ROBINS_2010,
    TIAN_PEARL_2002,
    TIAN_PEARL_2003,
    VAN_DER_ZANDER_2019,
    XU_2024,
    Procedure,
    Reference,
)
from .registry import Derivation, FormulaRecord, FormulaRegistry, Query
from .tian_identify import IdentifyFailure, analyze_tian, tian_identify

__version__ = "0.2.0"

__all__ = [
    "identify",
    "PROCEDURE_RUNNERS",
    "DAG",
    "as_dag",
    "ADMG",
    "as_graph",
    "admg_projection",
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
    "close_extra_variables",
    "IdentifyFailure",
    "tian_identify",
    "analyze_tian",
    "primal_fixable",
    "markov_pillow",
    "primal_expression",
    "analyze_primal",
    "CADMG",
    "reachable",
    "fixing_sequences",
    "analyze_fixing",
    "analyze_conditional_frontdoor",
    "conditional_frontdoor_conditions",
    "conditional_frontdoor_conditions_by_paths",
    "conditional_frontdoor_expression",
    "enumerate_conditional_frontdoor_pairs",
    "satisfies_conditional_frontdoor",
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
    "VAN_DER_ZANDER_2019",
    "TIAN_PEARL_2002",
    "TIAN_PEARL_2003",
    "HUANG_VALTORTA_2006",
    "BHATTACHARYA_NABI_SHPITSER_2022",
    "RICHARDSON_EVANS_ROBINS_SHPITSER_2023",
    "XU_2024",
    "IdFormulasError",
    "GraphError",
    "CycleError",
    "InvalidQueryError",
    "EnumerationLimitError",
    "ValidationError",
    "PositivityError",
]
