# IdTheory

Lean 4 statements and proofs about identification formulas on DAGs. The
discovery loop asks the reasoning model to prove, for a formula shape and a
graphical criterion, the two theorems below. They quantify over every DAG of
any size and every binding of the shape's roles to distinct variables.

- `Sufficient F C`: assuming the do-calculus (`DoCalculusAll`), the criterion
  implies that the bound formula identifies `P(y | do t)`.
- `Necessary F C`: if the bound formula identifies `P(y | do t)`, the
  criterion holds.

## Library (`IdTheory/`)

- `Basic.lean`: causal models with positive tables over finite value spaces,
  interventions (truncated factorization), formulas (`Term`), `Valid`,
  `ValidAll` (every finite value space), and `Term.map` (binding roles).
- `DoCalculus.lean`: ancestors, d-separation by moralization (`DSep`,
  symmetric by definition), mutilations `bar` and `under`, acyclicity, and
  the hypothesis `DoCalculus` stating Pearl's three rules (1995, Theorem 3).
  It is assumed, not proved, and appears in every theorem that uses it.
- `Route.lean`: derivations (total probability, sum-to-one factors,
  refactorization, the three rules) and their soundness (`Certifies.valid`,
  `Certifies.validAll`).
- `Models.lean`: models with rational tables (`RatModel`) and
  `not_validAll_of_rat`, which refutes validity with one explicit model.
- `Criterion.lean`: the criterion language (`Crit`, `Crit.Holds`), shared
  with Python (`discovery.loop.criterion_lang`), and the statements
  `Sufficient` and `Necessary`.
- `Mixed.lean`: ADMGs, and the same two statements for them.
- `Formula.lean`: formulas with nested sums and ratios (`Formula`), with
  the same notions of validity and the same statements
  (`Formula.Sufficient`, `Formula.Necessary`); `Formula.eval_ofTerm` shows
  that they agree with `Term` on sums of products. Import it separately.

`calibration/` holds a hand-written proof (back-door adjustment with one
variable, sufficiency, as a `Term` and as a `Formula`) checked by the same
pipeline as the model's proofs, and two tampered versions that the checker
must reject.

`reference/` holds the earlier finite characterizations over 4-node ADMGs.
It is not part of the library and is not shown to the reasoning model.

## Building and checking

Mathlib's files are many and small, which is slow on shared storage. So
`sbatch/lean_pack.sbatch` packs the toolchain and Mathlib's compiled files
into one archive, `code/experiments/lean/env.sh` unpacks it on a job's local
disk, and `code/experiments/lean/build.py` compiles this library with
`lean` directly. `sbatch/lean_check.sbatch` builds the library and checks
proofs with `python -m discovery.loop.lean SPEC BODY DIR`. That command
assembles the trusted header, the proof body and a footer that re-states
the theorem and prints its axioms.
