"""One-step discovery instructions shared by both prompt versions."""

INSTRUCTIONS = """Derive alternative identifying formulas for the interventional query on the
fully observed causal DAG below. Each formula must give the requested quantity
for every causal model compatible with the DAG wherever the required
conditionals are defined. Use only observational probabilities of the given
variables on the right-hand side. Keep the outcomes, interventions, and any
conditioning variables exactly as specified in the query.

Return the distinct formulas you can justify. Count expressions related by
probability identities that hold on every observational distribution as one
formula. For example, renaming a summation variable gives the same formula.

Write the observational right-hand side as a plain ASCII string in HiProF
syntax. The do(...) clause belongs to the input query. Use the DAG's variable
names exactly as given. The final outputs must
be the query outcomes. Any free inputs must be treatment or conditioning
variables from the query.

- Probability terms use lowercase p. In `p(A, B | C, D)`, commas separate
  variables and the vertical bar separates outputs from inputs.
- Multiply by juxtaposition, as in `p(A) p(B | A)`. Each factor supplies
  distinct outputs. Order the factors so each input is external to the product
  or supplied by an earlier factor.
- Bind variables with literal braces around both the variable list and the
  entire expression, as in `sum_{A, B} { p(A, B) p(C | A, B) }`. Each summed
  variable must be an output of the body. Integrals use the same form, as in
  `int_{A} { p(A, B) }`. For a bound copy, use a straight apostrophe
  consistently, as in `sum_{A'} { p(A') p(B | A') }`. Each base p term
  can contain only one occurrence of the same underlying variable.
- To condition a joint expression, `icd_{A | C} { p(A, B | C) }` gives
  `p(B | A, C)`. The denominator retains the body's inputs. With no body
  inputs, keep the bar as in `icd_{A |} { p(A, B) }`. A slash quotient takes
  two base probability terms, as in `(p(A, B | C) / p(A | C))`. Keep the
  parentheses when embedding such a quotient inside a larger expression.

Return only a JSON array. Put the observational expression alone in "formula"
and its brief graphical or algebraic justification in "derivation". The
following example answers p(B | do(A)) for the graph A -> B.
[{"formula": "p(B | A)", "derivation": "Setting A leaves the conditional law of B given A unchanged."}]"""
