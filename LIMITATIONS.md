# Limitations and TODOs

## Discovery and proof

- [ ] **Generate criteria for sets.** The [discovery loop](experiments/discovery_loop/README.md)
  proposes criteria for one variable per role. When \(A\) represents a set
  such as \(\{M,Z\}\), the proof step needs a supplied `exact_NN.json` with
  extra rules, including when a variable can be removed.
- [ ] Test live discovery on the six Guo shapes. Offline checks compiled
  all six definitions and replayed archived proofs for Guo shape 01 and
  a separate set example. Track proof reuse in future experiments.
- [ ] Formalize the Python-to-Lean translation, including joint probability
  expansion. Lean checks the translated statement under positivity and
  the stated do-calculus assumptions.
- [ ] Recheck proofs on library import. Scoring trusts the supplied JSON.

## Formula coverage

In one `guo_1a` run, 57 of 128 submissions reached the validity tables.
Skipped formulas are listed in `skipped.json` and may still be valid.

- [ ] Preserve overlapping primed variables in the [translator](src/formula_search/hiprof_to_expr.py).
- [ ] Try [grouping variables](experiments/established_papers/extract_shapes.py)
  before skipping a shape. Extraction allows two summed roles for flat
  single-output products and four for other supported expressions.
- [ ] Scale [validity tables](experiments/discovery_loop/tables.py) beyond two
  summed roles. A third raises the ADMG count from 34,752 to 29,983,744.

## Search

- [ ] Extend DAG-only agents and `span_solve` to hidden confounding.
- [ ] Support successive transport steps and test the Napkin example.
- [ ] Save search progress and stopping reasons. An empty bounded search
  leaves identifiability open.
- [ ] Let best-first choose the unresolved term and record token costs.
- [ ] Save malformed one-step replies and enforce paper dataset constraints.

## Verification and scoring

- [ ] Distinguish HiProF's linear Gaussian checks, derivations and Lean proofs.
- [ ] Extend library comparisons beyond single-treatment, single-outcome,
  unconditional queries. Report which translation failure skipped a
  comparison, and record procedure versions and enumeration limits.
- [ ] Cache [distance](src/distance_metric/README.md) checks and save seeds
  and uncertainty. Repeats affect the mean. Zero can mean too few formulas
  or no disagreement detected along sampled directed-edge additions.
- [ ] Report distinct validity domains, data needs, positivity requirements
  and statistical efficiency separately.
