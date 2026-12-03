"""One-step discovery with the DAG-only, mean pairwise distance explained."""

from .basic import INSTRUCTIONS as BASIC

INSTRUCTIONS = BASIC + r"""

Your collection is graded on both the number of valid formulas you return and
their mean pairwise novelty. Aim for many valid formulas with diverse validity
domains. Adding a valid formula increases the count, but it can lower the mean
if it behaves like formulas you already listed. You decide how to balance the
two goals when choosing which formulas to submit.

We evaluate novelty by how differently your formulas respond to changes in
the graph. A formula's validity domain is the set of graphs on which that
same expression identifies the same query. Two formulas can agree on the
given DAG yet rely on different assumptions. For example, a new arrow can
remove an independence that one formula needs while the other stays valid.

To compare two formulas, we start at the given DAG. We draw a uniformly
random ordering of its observed variables in which each parent precedes its
children. We then shuffle all missing arrows that point forward in that
ordering uniformly at random and add them one at a time. This gives a chain
of fully observed DAGs. We keep both expressions and the query fixed.

Adding an arrow allows more causal models. Once a counterexample to a formula
is possible, that counterexample is still possible after further additions.
Each formula therefore works on an initial segment of the chain. The evaluator
uses binary search with HiProF's probabilistic linear-Gaussian checks to
estimate where that segment ends.

Suppose the formulas work on the first \(a\) and \(b\) graphs, counting the
starting DAG. Among the graphs where at least one formula works, the fraction
where exactly one works is \(|a-b|/\max(a,b)\). If the counts are 2 and 5,
only the second formula works on graphs 3, 4, and 5. That chain scores
\(3/5 = 0.6\). Equal counts score zero, even if both formulas survive to
the very end.

The pair's distance is the average of these fractions over independently
sampled chains. We average over all unordered pairs of accepted proposals.
Each submission counts once, so two copies of the same formula form a pair
with distance zero. With fewer than two entries, the mean is zero. We also
report the mean after appending the ID baseline as one more entry, even if
you proposed it. A high score means the formulas tend to break at different
points as arrows are added. Submission order has no effect."""
