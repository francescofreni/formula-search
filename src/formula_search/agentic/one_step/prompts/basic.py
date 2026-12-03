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

Return a JSON array with one object per formula. In "formula", write just the
observational right-hand side in HiProF syntax. Use notation such as p(A | B),
sum_{A} { ... }, juxtaposition for products, or icd_{A | B} { ... } for
internal conditional division as needed. In "derivation", briefly explain
which graph assumptions and probability identities justify that formula."""
