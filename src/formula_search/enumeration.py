"""Enumerate the three bounded formula families used in the paper."""

from id_formulas import expressions as ex

from linear_id.admg import check_graph, oracle_for
from linear_id.dictionary import GRAMMARS, grammar_terms

from .baselines.library import linear_graph, supports_query, to_hiprof
from .docalculus import Query
from .graph import ADMG


def _lift_copy(term: ex.Expr, treatment: str) -> ex.Expr:
    """Let HiProF order factors across the treatment-copy sum."""
    if isinstance(term, ex.Sum) and isinstance(term.body, ex.Product):
        *outer, inner = term.body.factors
        if isinstance(inner, ex.Sum) and inner.over == {treatment}:
            copy = treatment + "'"
            body = ex.rename(inner.body, {treatment: copy})
            return ex.Sum(term.over | {copy}, ex.product([*outer, body]))
    return term


def enumerate_formulas(graph: ADMG, query: Query) -> list[str]:
    """Test every bounded candidate on the binary model of the input graph."""
    if not supports_query(query):
        raise ValueError(
            "Enumeration requires one treatment, one outcome and no conditions."
        )
    (treatment,) = query.treatments
    (outcome,) = query.outcomes
    model = linear_graph(graph)
    candidates = grammar_terms(
        model.nodes, treatment, outcome, s_max=2, c_max=3, grammars=GRAMMARS
    )
    formulas = []
    for family, term in candidates:
        oracle = oracle_for(term, treatment, outcome)
        if check_graph(model, oracle, term, treatment, outcome).valid:
            if family == "g1":
                term = _lift_copy(term, treatment)
            formulas.append(to_hiprof(term, query))
    return formulas
