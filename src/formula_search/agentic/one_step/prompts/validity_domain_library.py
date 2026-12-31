"""Add guidance on robustness, redundancy and novelty relative to the library."""

from .validity_domain_guided import INSTRUCTIONS as GUIDED

INSTRUCTIONS = GUIDED + """

Robustness alone earns no novelty bonus. Two formulas that both survive
every addition on a chain score zero on that chain.

Watch for redundancy. Many variations of the same adjustment strategy can
lower the mean pairwise distance if they tend to fail together.

When available, the separate library novelty score is the smallest
validity-domain distance from a proposal to any formula the library returns
for this graph and query. The library includes the g-formula, back-door and
front-door adjustment, ID over latent projections, nested fixing, and
conditional front-door adjustment.

A proposal far from the ID baseline can still score zero if another library
formula works on the same sampled graphs. A zero score does not prove the
expressions are equivalent. Consider which graph changes could distinguish
your candidate from familiar formulas as well as from your other proposals."""
