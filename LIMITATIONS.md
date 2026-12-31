# Limitations and TODOs

## Discovery and proof

- [ ] **Generate new criteria for sets.** Expanded scoring includes 66
  existing set procedures. The [discovery loop](experiments/discovery_loop/README.md)
  proposes criteria for one variable per role. When \(A\) represents a set
  such as \(\{M,Z\}\), the proof step needs a supplied `exact_NN.json` with
  extra rules, including when a variable can be removed.
- [ ] Test live discovery on the six Guo shapes. Offline checks compiled
  all six definitions and replayed archived proofs for Guo shape 01 and
  a separate set example. Track proof reuse in future experiments.
- [ ] Formalize the Python-to-Lean translation, including joint probability
  expansion. Lean checks the translated statement under positivity and
  the stated do-calculus assumptions.
- [ ] Automate a full `lake build Proofs` before release. Regenerating the
  library checks declarations and theorem statements without compiling the proofs.

## Formula coverage

Before functional filtering, 66 of 128 submissions in one `guo_1a` run reached six validity tables.
Skipped formulas are listed in `skipped.json` and may still be valid.

- [ ] Extend functional comparisons beyond binary variables and the 5,000-term
  solver limit. The current simplex test uses randomized polynomial checks.
  Unchecked formulas stay out of discovery.
- [ ] Preserve overlapping primed variables in the [translator](src/formula_search/hiprof_to_expr.py).
- [ ] Scale [validity tables](experiments/discovery_loop/tables.py) beyond two
  summed roles. A third raises the ADMG count from 34,752 to 29,983,744.

## Search

- [ ] Extend DAG-only agents and `span_solve` to hidden confounding.
- [ ] Support successive transport steps and test the Napkin example.
- [ ] Save search progress, stopping reasons and token usage for both agents.
  An empty bounded search leaves identifiability open.
- [ ] Let best-first choose which unresolved term to expand.
- [ ] Save malformed one-step replies. Enforce each paper's data constraints
  when checking proposed formulas.

## Verification and scoring

- [ ] Distinguish HiProF's linear Gaussian checks, derivations and Lean proofs.
- [ ] Extend library comparisons beyond single-treatment, single-outcome,
  unconditional queries. Report which translation failure skipped a
  comparison, and record procedure versions and enumeration limits.
- [ ] Reuse saved [validity profiles](src/distance_metric/README.md) across
  runs and report sampling seeds and uncertainty. Repeats affect the mean.
  Zero can mean too few formulas or no disagreement on the sampled chains.
- [ ] Report distinct validity domains, data needs, positivity requirements
  and statistical efficiency separately.
