"""Render one-step discovery prompts for the same graph and target."""

from ....docalculus import Query
from ....graph import ADMG
from .basic import INSTRUCTIONS as BASIC
from .validity_domain import INSTRUCTIONS as VALIDITY_DOMAIN

PROMPTS = {"basic": BASIC, "validity-domain": VALIDITY_DOMAIN}


def render_prompt(graph: ADMG, query: Query, *, variant: str = "basic") -> str:
    """Fill the selected prompt with a validated DAG and interventional query."""
    if variant not in PROMPTS:
        raise ValueError(f"Unknown one-step prompt: {variant}")
    return f"{PROMPTS[variant]}\n\nDAG: {graph}\nInterventional query: {query}"
