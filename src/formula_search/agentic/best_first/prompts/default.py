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

Each option is a legal move on this DAG. In an expansion, query is the term
being derived. do_calculus_path shows how the engine reached equivalent_query.
The rule names the operation. For example, base uses an observational probability
directly. Compare from_equation with resulting_equation to see the change.
premises lists the subqueries this rule introduces. pending lists all terms
still marked UNRESOLVED. An empty pending list means the formula is ready
to submit. Choosing submit on a later move sends it to HiProF.

You control one search across all open branches. Every selection costs one
move. Accepted submissions join known_formulas. Unchosen options stay
available, so you can return to an earlier branch on any turn.

Given what you have already found and the moves you have left, where should
you search next? The options are shuffled. Return only a JSON object with
the single key "move" and the integer id of your chosen option."""
