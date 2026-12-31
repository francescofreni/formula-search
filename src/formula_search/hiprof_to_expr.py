"""Convert a HiProF observational formula to the library's Expr format."""

from collections.abc import Iterable

from hiprof.formula import formula as hp
from hiprof.formula import parse_and_validate
from hiprof.formula.validation import validate
from id_formulas import expressions as ex


def to_expr(formula: str) -> ex.Expr:
    """Parse HiProF syntax, preserving the scope of primed summation variables."""
    parsed = parse_and_validate(formula)
    free = parsed.signature.inputs | parsed.signature.outputs
    if any(v.copy_index is not None for v in free):
        raise ValueError("A primed variable must be summed out.")
    return _convert(parsed.formula)


def _sum(variables: Iterable[hp.Variable], body: hp.Formula) -> ex.Expr:
    nodes = body.factors if isinstance(body, hp.Product) else (body,)
    factors = []
    for node in nodes:
        sig = validate(node).signature
        factors.append((sig.inputs | sig.outputs, _convert(node)))
    result = _scope(frozenset(variables), factors)
    if result is None:
        raise ValueError("Overlapping copies cannot share an Expr scope.")
    return result


def _scope(
    over: frozenset[hp.Variable],
    factors: list[tuple[frozenset[hp.Variable], ex.Expr]],
) -> ex.Expr | None:
    """Restore nested sums for overlapping copies and treatment copies."""
    free = frozenset().union(*(vs for vs, _ in factors))
    copies = [
        v for v in over if any(u != v and u.name == v.name for u in free)
    ]
    if not copies and len(over) > 1:
        # A treatment copy may appear without the fixed treatment.
        primed = [v for v in over if v.copy_index is not None]
        if len(primed) == 1:
            copies = primed
    if not copies:
        return ex.marginalize(
            (v.name for v in over), ex.product([f for _, f in factors])
        )

    # Sum out one copy inside only the factors that use it. Try a different
    # order if this would capture another copy later.
    for v in sorted(copies, key=lambda v: (v.copy_index is None, str(v))):
        used = [(vs, f) for vs, f in factors if v in vs]
        scope = frozenset().union(*(vs for vs, _ in used)) - {v}
        if any(u.name == v.name for u in scope):
            continue
        inner = ex.marginalize([v.name], ex.product([f for _, f in used]))
        rest = [(vs, f) for vs, f in factors if v not in vs]
        result = _scope(over - {v}, [*rest, (scope, inner)])
        if result is not None:
            return result
    return None


def _convert(node: hp.Formula) -> ex.Expr:
    if isinstance(node, hp.BaseKernel):
        if node.treatments:
            raise ValueError("Expected an observational formula.")
        return ex.Prob(
            frozenset(v.name for v in node.outputs),
            frozenset(v.name for v in node.inputs),
        )
    if isinstance(node, hp.Product):
        return ex.product([_convert(f) for f in node.factors])
    if isinstance(node, hp.Marginalisation):
        return _sum(node.variables, node.body)
    if isinstance(node, hp.InternalConditionalDivision):
        body = _convert(node.body)
        outputs = {v.name for v in validate(node.body).signature.outputs}
        given = outputs.intersection(v.name for v in node.denominator_inputs)
        target = {v.name for v in node.denominator_outputs}
        denominator = ex.marginalize(outputs - target - given, body)
        if given:
            denominator = ex.Ratio(
                denominator, ex.marginalize(outputs - given, body)
            )
        return ex.Ratio(body, denominator)
    raise TypeError(f"Unexpected HiProF node: {node!r}")
