"""Render one-step discovery prompts for the same graph and target."""

from ....docalculus import Query
from ....graph import ADMG
from .basic import INSTRUCTIONS as BASIC
from .count_only import INSTRUCTIONS as COUNT_ONLY
from .validity_domain import INSTRUCTIONS as VALIDITY_DOMAIN
from .validity_domain_guided import INSTRUCTIONS as GUIDED
from .validity_domain_library import INSTRUCTIONS as LIBRARY

PROMPTS = {
    "basic": BASIC,
    "count-only": COUNT_ONLY,
    "validity-domain": VALIDITY_DOMAIN,
    "validity-domain-guided": GUIDED,
    "validity-domain-library": LIBRARY,
}


def render_prompt(graph: ADMG, query: Query, *, variant: str = "basic") -> str:
    """Fill the selected prompt with a validated DAG and interventional query."""
    if variant not in PROMPTS:
        raise ValueError(f"Unknown one-step prompt: {variant}")
    return f"{PROMPTS[variant]}\n\nDAG: {graph}\nInterventional query: {query}"
