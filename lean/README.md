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

`Proofs/` holds the proofs found by the discovery loop (see below).

`reference/` holds the earlier finite characterizations over 4-node ADMGs,
which are not the general proofs of `Proofs/`. It is not part of the library
and is not shown to the reasoning model.

## Proved shapes (`Proofs/`)

For each shape below, the criterion is proved both sufficient and necessary,
for every DAG and every ADMG of any size and every binding of the roles to
distinct variables. Shapes with only one direction proved are not included.

| Shape | Formula for `P(y \| do(t))` | Sufficiency | Necessity |
|---|---|---|---|
| 00 | `Σ_{a, b} P(a \| b) P(b \| t) P(y \| a)` | [Sufficient](Proofs/Shape00/Sufficient.lean) | [Necessary](Proofs/Shape00/Necessary.lean) |
| 02 | `Σ_{a, b} P(a \| b) P(b \| t) P(y \| a, b, t)` | [Sufficient](Proofs/Shape02/Sufficient.lean) | [Necessary](Proofs/Shape02/Necessary.lean) |
| 03 | `Σ_{a, b} P(a \| b) P(b \| t) P(y \| a, t)` | [Sufficient](Proofs/Shape03/Sufficient.lean) | [Necessary](Proofs/Shape03/Necessary.lean) |
| 05 | `Σ_{a, b} P(a \| b, t) P(b \| t) P(y \| a, b)` | [Sufficient](Proofs/Shape05/Sufficient.lean) | [Necessary](Proofs/Shape05/Necessary.lean) |
| 06 | `Σ_{a, b} P(a \| b, t) P(b) P(y \| a)` | [Sufficient](Proofs/Shape06/Sufficient.lean) | [Necessary](Proofs/Shape06/Necessary.lean) |
| 07 | `Σ_{a, b} P(a \| b, t) P(b) P(y \| a, b)` | [Sufficient](Proofs/Shape07/Sufficient.lean) | [Necessary](Proofs/Shape07/Necessary.lean) |
| 08 | `Σ_{a, b} P(a \| b, t) P(b) P(y \| a, t)` | [Sufficient](Proofs/Shape08/Sufficient.lean) | [Necessary](Proofs/Shape08/Necessary.lean) |
| 09 | `Σ_{a, b} P(a \| t) P(b \| t) P(y \| a, b)` | [Sufficient](Proofs/Shape09/Sufficient.lean) | [Necessary](Proofs/Shape09/Necessary.lean) |
| 10 | `Σ_{a, b} P(a \| t) P(b \| t) P(y \| a, b, t)` | [Sufficient](Proofs/Shape10/Sufficient.lean) | [Necessary](Proofs/Shape10/Necessary.lean) |
| 12 | `Σ_{a, b} P(a \| t) P(b) P(y \| a, b, t)` | [Sufficient](Proofs/Shape12/Sufficient.lean) | [Necessary](Proofs/Shape12/Necessary.lean) |
| 13 | `Σ_{a, b} P(a) P(b) P(y \| a, b, t)` | [Sufficient](Proofs/Shape13/Sufficient.lean) | [Necessary](Proofs/Shape13/Necessary.lean) |
| 14 | `Σ_{a} P(a \| t) P(y \| a)` | [Sufficient](Proofs/Shape14/Sufficient.lean) | [Necessary](Proofs/Shape14/Necessary.lean) |

Each file states the formula `F` and the criterion `C`, followed by the proof
written by the reasoning model. It ends with a check of the statement on
DAGs, its corollary on ADMGs, and a print of the axioms used.

- Sufficiency is proved under the hypothesis `DoCalculusAll`, the three rules
  of the do-calculus. Necessity uses no such hypothesis.
- Every theorem depends only on Lean's standard axioms `propext`,
  `Classical.choice` and `Quot.sound`.

### Criteria

`G[bar X]` is `G` without the edges into `X`, `G[under X]` is `G` without the
edges out of `X`, `An(Y)` is the set of ancestors of `Y`, and `⊥` is
d-separation (on an ADMG, in its hidden-variable DAG).

**Shape 00:** `Σ_{a, b} P(a | b) P(b | t) P(y | a)` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G)`
2. `¬(T ∈ An(Y) in G) ∧ ({B} ⊥ {A} | {} in G)`
3. `¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)`
4. `(T ∈ An(Y) in G) ∧ ¬(T ∈ An(Y) in G[bar B]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (B ∈ An(A) in G) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {A} | {} in G[under B]) ∧ ({A} ⊥ {Y} | {} in G[under A])`

**Shape 02:** `Σ_{a, b} P(a | b) P(b | t) P(y | a, b, t)` is valid if and only if any of these clauses holds:

1. `({Y} ⊥ {T} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G)`
2. `({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G)`
3. `({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({B} ⊥ {T} | {} in G[under T])`
4. `({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({Y} ⊥ {B} | {T} in G[bar T])`

**Shape 03:** `Σ_{a, b} P(a | b) P(b | t) P(y | a, t)` is valid if and only if any of these clauses holds:

1. `({Y} ⊥ {A} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])`
2. `({A} ⊥ {T} | {B} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])`
3. `({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({A} ⊥ {B} | {} in G)`
4. `({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({B} ⊥ {T} | {} in G)`

**Shape 05:** `Σ_{a, b} P(a | b, t) P(b | t) P(y | a, b)` is valid if and only if any of these clauses holds:

1. `(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)`
2. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A, B} | {} in G)`
3. `¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A, B} | {} in G)`
4. `¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {B} in G)`
5. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {B} in G)`
6. `¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)`
7. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)`

**Shape 06:** `Σ_{a, b} P(a | b, t) P(b) P(y | a)` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)`
2. `¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)`
3. `(T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])`
4. `(T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T])`

**Shape 07:** `Σ_{a, b} P(a | b, t) P(b) P(y | a, b)` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)`
2. `¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)`
3. `(T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)`
4. `(T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G)`

**Shape 08:** `Σ_{a, b} P(a | b, t) P(b) P(y | a, t)` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {B} | {} in G)`
2. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)`
3. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)`
4. `¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G)`

**Shape 09:** `Σ_{a, b} P(a | t) P(b | t) P(y | a, b)` is valid if and only if any of these clauses holds:

1. `(({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))`
2. `(({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G)`
3. `(({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))`
4. `(({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G)`
5. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G)`

**Shape 10:** `Σ_{a, b} P(a | t) P(b | t) P(y | a, b, t)` is valid if and only if this holds:

1. `({Y} ⊥ {T} | {} in G[under T]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {A} | {B, T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G))`

**Shape 12:** `Σ_{a, b} P(a | t) P(b) P(y | a, b, t)` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)`
2. `¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)`
3. `¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G)`

**Shape 13:** `Σ_{a, b} P(a) P(b) P(y | a, b, t)` is valid if and only if any of these clauses holds:

1. `({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])`
2. `({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])`
3. `({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])`
4. `({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T])`

**Shape 14:** `Σ_{a} P(a | t) P(y | a)` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)`
2. `({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)`
3. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G)`

## Building and checking

Install [elan](https://github.com/leanprover/elan), which provides the Lean
version in `lean-toolchain`. Then, from this folder:

```bash
lake exe cache get   # download the compiled Mathlib (several GB on disk)
lake build           # the library IdTheory
lake build Proofs    # check every proof in Proofs/
```

To check one theorem and see the axioms it uses:

```bash
lake build Proofs.Shape07.Necessary
```

A `sorry` in a proof would appear as a warning and as the axiom `sorryAx`.
The discovery loop checks proofs with `python -m discovery.loop.lean SPEC
BODY DIR`, which assembles the same files and also rejects proofs that use
banned constructs or other axioms.
