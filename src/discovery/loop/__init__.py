"""The discovery loop: Codex proposes, exact checks and Lean decide.

Each iteration samples a DAG or an ADMG and finds, with the linear system,
the valid formulas that the current library does not return on it (the
gap). It then asks the reasoning model for a graphical criterion of each
shape in the gap (conjecture), and for Lean proofs that the criterion is
sufficient and necessary (prove). Procedures with both proofs augment the
library for the next iteration.
"""
