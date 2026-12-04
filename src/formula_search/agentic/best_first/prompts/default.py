"""Default instructions for a best-first search decision."""

INSTRUCTIONS = """Discover as many distinct, valid identifying formulas for the target as you can.
Each formula must express the target using only observational probabilities
and be valid on the given DAG. Aim for formulas that remain valid under
different changes to the graph.

Your collection is graded on both the number of accepted submissions and their
mean pairwise distance. To compare two formulas, we hold both expressions and
the target fixed. We sample a variable ordering consistent with the DAG and
add missing forward arrows one at a time in random order. Suppose one formula
works on the first 2 graphs and the other on the first 5, counting the starting
DAG. Exactly one works on 3 of those 5 graphs, so that chain scores 3/5 = 0.6.
We average over chains and then over pairs of accepted submissions. Repeating
a formula or renaming a summation variable gives zero distance to the original.
Adding a similar formula can increase the count while lowering the mean.

You control one search across all open branches. Each option shows which
partial formula you would expand (from_equation), how (rule), and what you
would get (resulting_equation). UNRESOLVED marks a term still to derive.
Every selection costs one move. Choose submit to send a completed formula to
HiProF. An accepted submission joins known_formulas, and the other options
stay available. You can return to an earlier branch on any turn.

Given what you have already found and the moves you have left, where should
you search next? The options are shuffled. Return only a JSON object with
the single key "move" and the integer id of your chosen option."""
