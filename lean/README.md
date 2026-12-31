# IdTheory

The standalone development states sufficiency with a `DoCalculusAll`
premise. The [PearlDoCalculus bridge](BRIDGE.md) proves that premise in a
separate build and specializes the archived theorems.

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

The archive covers 66 formulas, each with a sufficiency and a necessity
proof for individual variables (`Proofs/ShapeNN/`) and for sets of
variables (`Proofs/SetShapeNN/`). The table below links the scalar proofs.
For the corresponding set proofs, use the same number, for example
[SetShape19](Proofs/SetShape19/). The `IdTheory/Set*.lean` modules
define how to bind, remove and move variables between roles.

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
| 11 | `Σ_{a, b} P(a \| t) P(b) P(y \| a, b)` | [Sufficient](Proofs/Shape11/Sufficient.lean) | [Necessary](Proofs/Shape11/Necessary.lean) |
| 12 | `Σ_{a, b} P(a \| t) P(b) P(y \| a, b, t)` | [Sufficient](Proofs/Shape12/Sufficient.lean) | [Necessary](Proofs/Shape12/Necessary.lean) |
| 13 | `Σ_{a, b} P(a) P(b) P(y \| a, b, t)` | [Sufficient](Proofs/Shape13/Sufficient.lean) | [Necessary](Proofs/Shape13/Necessary.lean) |
| 14 | `Σ_{a} P(a \| t) P(y \| a)` | [Sufficient](Proofs/Shape14/Sufficient.lean) | [Necessary](Proofs/Shape14/Necessary.lean) |
| 15 | `Σ_{a, b} P(a \| b, t) P(b \| t) [Σ_{t'} P(t' \| a) P(y \| a, b, t')]` | [Sufficient](Proofs/Shape15/Sufficient.lean) | [Necessary](Proofs/Shape15/Necessary.lean) |
| 17 | `Σ_{a, b} P(a \| b, t) P(b \| t) [Σ_{t'} P(t') P(y \| a, b, t')]` | [Sufficient](Proofs/Shape17/Sufficient.lean) | [Necessary](Proofs/Shape17/Necessary.lean) |
| 18 | `Σ_{a, b} P(a \| b, t) P(b) [Σ_{t'} P(t' \| b) P(y \| a, b, t')]` | [Sufficient](Proofs/Shape18/Sufficient.lean) | [Necessary](Proofs/Shape18/Necessary.lean) |
| 19 | `Σ_{a, b} P(a \| b, t) P(b) [Σ_{t'} P(t' \| b) P(y \| a, t')]` | [Sufficient](Proofs/Shape19/Sufficient.lean) | [Necessary](Proofs/Shape19/Necessary.lean) |
| 20 | `Σ_{a, b} P(a \| b, t) P(b) [Σ_{t'} P(t') P(y \| a, b, t')]` | [Sufficient](Proofs/Shape20/Sufficient.lean) | [Necessary](Proofs/Shape20/Necessary.lean) |
| 21 | `Σ_{a, b} P(a \| b, t) P(b) [Σ_{t'} P(t') P(y \| a, t')]` | [Sufficient](Proofs/Shape21/Sufficient.lean) | [Necessary](Proofs/Shape21/Necessary.lean) |
| 22 | `Σ_{a, b} P(a \| t) P(b \| t) [Σ_{t'} P(t' \| a) P(y \| a, b, t')]` | [Sufficient](Proofs/Shape22/Sufficient.lean) | [Necessary](Proofs/Shape22/Necessary.lean) |
| 23 | `Σ_{a, b} P(a \| t) P(b \| t) [Σ_{t'} P(t') P(y \| a, b, t')]` | [Sufficient](Proofs/Shape23/Sufficient.lean) | [Necessary](Proofs/Shape23/Necessary.lean) |
| 24 | `Σ_{a, b} P(a \| t) P(y \| a, b, t) [Σ_{t'} P(b \| a, t') P(t')]` | [Sufficient](Proofs/Shape24/Sufficient.lean) | [Necessary](Proofs/Shape24/Necessary.lean) |
| 25 | `Σ_{a, b} P(a \| t) P(y \| b, t) [Σ_{t'} P(b \| a, t') P(t')]` | [Sufficient](Proofs/Shape25/Sufficient.lean) | [Necessary](Proofs/Shape25/Necessary.lean) |
| 26 | `[Σ_{a, b} P(a) P(b) P(t \| a, b) P(y \| a, b, t)] / [Σ_{a, b, y'} P(a) P(b) P(t \| a, b) P(y' \| a, b, t)]` | [Sufficient](Proofs/Shape26/Sufficient.lean) | [Necessary](Proofs/Shape26/Necessary.lean) |
| 27 | `[Σ_{a, b} P(a) P(b) P(t \| a, b) P(y \| a, t)] / [Σ_{a, b, y'} P(a) P(b) P(t \| a, b) P(y' \| a, t)]` | [Sufficient](Proofs/Shape27/Sufficient.lean) | [Necessary](Proofs/Shape27/Necessary.lean) |
| 28 | `Σ_{a} P(a \| t) [[Σ_{b} P(b) P(t \| a, b) P(y \| a, b, t)] / [Σ_{b, y'} P(b) P(t \| a, b) P(y' \| a, b, t)]]` | [Sufficient](Proofs/Shape28/Sufficient.lean) | [Necessary](Proofs/Shape28/Necessary.lean) |
| 29 | `Σ_{a} P(a \| t) [[Σ_{b} P(b) P(t \| a, b) P(y \| b, t)] / [Σ_{b, y'} P(b) P(t \| a, b) P(y' \| b, t)]]` | [Sufficient](Proofs/Shape29/Sufficient.lean) | [Necessary](Proofs/Shape29/Necessary.lean) |
| 30 | `Σ_{a} P(a) [[Σ_{b} P(b \| a) P(t \| a, b, y) P(y \| b)] / [Σ_{b, y'} P(b \| a) P(t \| a, b, y') P(y' \| b)]]` | [Sufficient](Proofs/Shape30/Sufficient.lean) | [Necessary](Proofs/Shape30/Necessary.lean) |
| 31 | `Σ_{a} P(a) [[Σ_{b} P(b \| a) P(t \| b) P(y \| a, b, t)] / [Σ_{b, y'} P(b \| a) P(t \| b) P(y' \| a, b, t)]]` | [Sufficient](Proofs/Shape31/Sufficient.lean) | [Necessary](Proofs/Shape31/Necessary.lean) |
| 32 | `Σ_{a} P(a) [[Σ_{b} P(b) P(t \| a, b) P(y \| a, b, t)] / [Σ_{b, y'} P(b) P(t \| a, b) P(y' \| a, b, t)]]` | [Sufficient](Proofs/Shape32/Sufficient.lean) | [Necessary](Proofs/Shape32/Necessary.lean) |
| 33 | `Σ_{a} P(a) [[Σ_{b} P(b) P(t \| a, b) P(y \| b, t)] / [Σ_{b, y'} P(b) P(t \| a, b) P(y' \| b, t)]]` | [Sufficient](Proofs/Shape33/Sufficient.lean) | [Necessary](Proofs/Shape33/Necessary.lean) |
| 34 | `Σ_{a} P(a) [[Σ_{b} P(b) P(t \| a, y) P(y \| a, b)] / [Σ_{b, y'} P(b) P(t \| a, y') P(y' \| a, b)]]` | [Sufficient](Proofs/Shape34/Sufficient.lean) | [Necessary](Proofs/Shape34/Necessary.lean) |
| 35 | `Σ_{a, b} P(a) P(y \| a, b, t) [Σ_{t'} P(b \| a, t') P(t')]` | [Sufficient](Proofs/Shape35/Sufficient.lean) | [Necessary](Proofs/Shape35/Necessary.lean) |
| 36 | `Σ_{a, b} P(a) P(y \| a, b, t) [Σ_{t'} P(b \| t') P(t' \| a)]` | [Sufficient](Proofs/Shape36/Sufficient.lean) | [Necessary](Proofs/Shape36/Necessary.lean) |
| 37 | `Σ_{a, b} P(a) P(y \| b, t) [Σ_{t'} P(b \| a, t') P(t')]` | [Sufficient](Proofs/Shape37/Sufficient.lean) | [Necessary](Proofs/Shape37/Necessary.lean) |
| 38 | `Σ_{a, b} P(a \| t) P(y \| b, t) [Σ_{t'} P(b \| t') P(t' \| a)]` | [Sufficient](Proofs/Shape38/Sufficient.lean) | [Necessary](Proofs/Shape38/Necessary.lean) |
| 39 | `Σ_{a, b} P(a \| t) P(y \| a, b, t) [Σ_{t'} P(b \| t') P(t' \| a)]` | [Sufficient](Proofs/Shape39/Sufficient.lean) | [Necessary](Proofs/Shape39/Necessary.lean) |
| 40 | `Σ_{a, b} P(a \| t) P(b) [Σ_{t'} P(t' \| b) P(y \| a, b, t')]` | [Sufficient](Proofs/Shape40/Sufficient.lean) | [Necessary](Proofs/Shape40/Necessary.lean) |
| 41 | `Σ_{a, b} P(a \| b) P(b \| t) [Σ_{t'} P(t') P(y \| a, b, t')]` | [Sufficient](Proofs/Shape41/Sufficient.lean) | [Necessary](Proofs/Shape41/Necessary.lean) |
| 42 | `Σ_{a, b} P(a \| b, t) P(b) [Σ_{t'} P(t' \| a) P(y \| a, b, t')]` | [Sufficient](Proofs/Shape42/Sufficient.lean) | [Necessary](Proofs/Shape42/Necessary.lean) |
| 43 | `Σ_{a, b} P(a \| t) P(b) [Σ_{t'} P(t') P(y \| a, b, t')]` | [Sufficient](Proofs/Shape43/Sufficient.lean) | [Necessary](Proofs/Shape43/Necessary.lean) |
| 44 | `Σ_{a, b} P(a \| b) P(b \| t) [Σ_{t'} P(t' \| a) P(y \| a, b, t')]` | [Sufficient](Proofs/Shape44/Sufficient.lean) | [Necessary](Proofs/Shape44/Necessary.lean) |
| 45 | `Σ_{a, b} P(a \| b) P(b \| t) [Σ_{t'} P(t' \| a) P(y \| b, t')]` | [Sufficient](Proofs/Shape45/Sufficient.lean) | [Necessary](Proofs/Shape45/Necessary.lean) |
| 46 | `Σ_{a, b} P(a \| b, t) P(b \| t) [Σ_{t'} P(t' \| b) P(y \| a, t')]` | [Sufficient](Proofs/Shape46/Sufficient.lean) | [Necessary](Proofs/Shape46/Necessary.lean) |
| 47 | `Σ_{a, b} P(a \| t) P(b \| t) [Σ_{t'} P(t' \| a) P(y \| b, t')]` | [Sufficient](Proofs/Shape47/Sufficient.lean) | [Necessary](Proofs/Shape47/Necessary.lean) |
| 48 | `Σ_{a, b} P(a \| t) P(y \| a, b) [Σ_{t'} P(b \| a, t') P(t')]` | [Sufficient](Proofs/Shape48/Sufficient.lean) | [Necessary](Proofs/Shape48/Necessary.lean) |
| 49 | `Σ_{a, b} P(a \| b, t) P(b) [Σ_{t'} P(t' \| a, b) P(y \| a, t')]` | [Sufficient](Proofs/Shape49/Sufficient.lean) | [Necessary](Proofs/Shape49/Necessary.lean) |
| 50 | `Σ_{a, b} P(a \| t) P(b) [Σ_{t'} P(t' \| a) P(y \| a, b, t')]` | [Sufficient](Proofs/Shape50/Sufficient.lean) | [Necessary](Proofs/Shape50/Necessary.lean) |
| 51 | `Σ_{a, b} P(a \| t) [Σ_{t'} P(b \| a, t') P(t') P(y \| b, t')]` | [Sufficient](Proofs/Shape51/Sufficient.lean) | [Necessary](Proofs/Shape51/Necessary.lean) |
| 52 | `Σ_{a, b} P(a \| t) P(b) [Σ_{t'} P(t' \| a, b) P(y \| a, t')]` | [Sufficient](Proofs/Shape52/Sufficient.lean) | [Necessary](Proofs/Shape52/Necessary.lean) |
| 53 | `Σ_{a, b} P(a \| b, t) P(b) [[P(t \| a, b, y) P(y \| b)] / [Σ_{y'} P(t \| a, b, y') P(y' \| b)]]` | [Sufficient](Proofs/Shape53/Sufficient.lean) | [Necessary](Proofs/Shape53/Necessary.lean) |
| 54 | `Σ_{a, b} P(a \| b, t) P(b) [[P(t \| b, y) P(y \| a, b)] / [Σ_{y'} P(t \| b, y') P(y' \| a, b)]]` | [Sufficient](Proofs/Shape54/Sufficient.lean) | [Necessary](Proofs/Shape54/Necessary.lean) |
| 55 | `Σ_{a, b} P(a \| t) P(b) [[P(t \| a, b, y) P(y \| b)] / [Σ_{y'} P(t \| a, b, y') P(y' \| b)]]` | [Sufficient](Proofs/Shape55/Sufficient.lean) | [Necessary](Proofs/Shape55/Necessary.lean) |
| 56 | `Σ_{a, b} P(a \| b) P(b) [[P(t \| a, b, y) P(y \| b)] / [Σ_{y'} P(t \| a, b, y') P(y' \| b)]]` | [Sufficient](Proofs/Shape56/Sufficient.lean) | [Necessary](Proofs/Shape56/Necessary.lean) |
| 57 | `Σ_{a, b} P(a) P(b) [[P(t \| a, b, y) P(y \| a)] / [Σ_{y'} P(t \| a, b, y') P(y' \| a)]]` | [Sufficient](Proofs/Shape57/Sufficient.lean) | [Necessary](Proofs/Shape57/Necessary.lean) |
| 58 | `Σ_{a} P(a) [[Σ_{b} P(b \| a) P(t \| a, b, y) P(y \| a)] / [Σ_{b, y'} P(b \| a) P(t \| a, b, y') P(y' \| a)]]` | [Sufficient](Proofs/Shape58/Sufficient.lean) | [Necessary](Proofs/Shape58/Necessary.lean) |
| 59 | `Σ_{a} P(a) [[Σ_{b} P(b \| y) P(t \| a, b, y) P(y \| a)] / [Σ_{b, y'} P(b \| y') P(t \| a, b, y') P(y' \| a)]]` | [Sufficient](Proofs/Shape59/Sufficient.lean) | [Necessary](Proofs/Shape59/Necessary.lean) |
| 60 | `Σ_{a} P(a) [[Σ_{b} P(b) P(t \| a, b, y) P(y \| a)] / [Σ_{b, y'} P(b) P(t \| a, b, y') P(y' \| a)]]` | [Sufficient](Proofs/Shape60/Sufficient.lean) | [Necessary](Proofs/Shape60/Necessary.lean) |
| 61 | `Σ_{a, b} P(a \| t) P(b) [[P(t \| b, y) P(y \| a, b)] / [Σ_{y'} P(t \| b, y') P(y' \| a, b)]]` | [Sufficient](Proofs/Shape61/Sufficient.lean) | [Necessary](Proofs/Shape61/Necessary.lean) |
| 62 | `Σ_{a, b} P(a \| b) P(b) [[P(t \| b, y) P(y \| a, b)] / [Σ_{y'} P(t \| b, y') P(y' \| a, b)]]` | [Sufficient](Proofs/Shape62/Sufficient.lean) | [Necessary](Proofs/Shape62/Necessary.lean) |
| 63 | `Σ_{a, b} P(a) P(b) [[P(t \| a, y) P(y \| a, b)] / [Σ_{y'} P(t \| a, y') P(y' \| a, b)]]` | [Sufficient](Proofs/Shape63/Sufficient.lean) | [Necessary](Proofs/Shape63/Necessary.lean) |
| 64 | `Σ_{a, b} P(a \| b) P(b \| t) [[P(t \| a, b, y) P(y \| a)] / [Σ_{y'} P(t \| a, b, y') P(y' \| a)]]` | [Sufficient](Proofs/Shape64/Sufficient.lean) | [Necessary](Proofs/Shape64/Necessary.lean) |
| 65 | `Σ_{a, b} P(a \| b) P(b \| t) [[P(t \| a, y) P(y \| a, b)] / [Σ_{y'} P(t \| a, y') P(y' \| a, b)]]` | [Sufficient](Proofs/Shape65/Sufficient.lean) | [Necessary](Proofs/Shape65/Necessary.lean) |
| 66 | `Σ_{a, b} P(a \| b, t) P(b) [[P(t \| a, b, y) P(y \| a)] / [Σ_{y'} P(t \| a, b, y') P(y' \| a)]]` | [Sufficient](Proofs/Shape66/Sufficient.lean) | [Necessary](Proofs/Shape66/Necessary.lean) |
| 67 | `Σ_{a, b} P(a \| b, t) P(b) [[P(t \| a, y) P(y \| a, b)] / [Σ_{y'} P(t \| a, y') P(y' \| a, b)]]` | [Sufficient](Proofs/Shape67/Sufficient.lean) | [Necessary](Proofs/Shape67/Necessary.lean) |
| 68 | `Σ_{a} P(a) [[Σ_{b} P(b \| a) P(t \| a, y) P(y \| b)] / [Σ_{b, y'} P(b \| a) P(t \| a, y') P(y' \| b)]]` | [Sufficient](Proofs/Shape68/Sufficient.lean) | [Necessary](Proofs/Shape68/Necessary.lean) |

In shapes 15 to 68, `t'` and `y'` are summed copies of the treatment and the
outcome, and the formulas are of type `Formula` (`Formula.lean`) instead of
`Term`, with the statements `Formula.Sufficient` and `Formula.Necessary`.
Shape 16 is shape 15 with `a` and `b` swapped, so it has no files of its own.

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

**Shape 11:** `Σ_{a, b} P(a | t) P(b) P(y | a, b)` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)`
2. `¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)`
3. `¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)`
4. `({Y} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])`
5. `¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G)`
6. `({A} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A} in G[bar T,A]) ∧ ¬(A ∈ An(B) in G) ∧ ({Y} ⊥ {A} | {B} in G[under A])`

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

**Shape 15:** `Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t' | a) P(y | a, b, t')]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`
2. `(({T} ⊥ {B} | {A} in G) ∨ ({B} ⊥ {Y} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {} in G)) ∧ ¬(T ∈ An(Y) in G)`
3. `¬(T ∈ An(A) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {B} | {A} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G[under B]) ∧ ({T} ⊥ {Y} | {A} in G[bar B,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {T} in G[bar T]))`

**Shape 17:** `Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`
2. `({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])`

**Shape 18:** `Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))`
2. `¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)`
3. `¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])`

**Shape 19:** `Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, t')]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({A} ⊥ {Y} | {T} in G))`
2. `(({B} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar A,T]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])`
3. `({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T])`

**Shape 20:** `Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))`
2. `({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])`
3. `¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])`
4. `({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])`

**Shape 21:** `Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, t')]` is valid if and only if this holds:

1. `¬(T ∈ An(Y) in G[bar A]) ∧ (({A} ⊥ {Y} | {T} in G) ∨ (((({T} ⊥ {A} | {B} in G[under T]) ∧ ¬(T ∈ An(B) in G)) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G))) ∧ ((({A} ⊥ {Y} | {T} in G[under A]) ∧ ¬(A ∈ An(T) in G)) ∨ ({T} ⊥ {A} | {} in G) ∨ (¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G)))))`

**Shape 22:** `Σ_{a, b} P(a | t) P(b | t) [Σ_{t'} P(t' | a) P(y | a, b, t')]` is valid if and only if any of these clauses holds:

1. `({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ (({Y} ⊥ {A} | {B, T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G) ∨ ({A} ⊥ {B} | {T} in G))`
2. `({T} ⊥ {Y} | {} in G[bar T]) ∧ ({Y} ⊥ {B} | {A, T} in G) ∧ (({A} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))`
3. `({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({B} ⊥ {T} | {} in G) ∧ (({Y} ⊥ {A} | {B} in G) ∨ (({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)))`
4. `({T} ⊥ {Y} | {} in G[bar T,B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {} in G[bar T; under B]) ∧ ({B} ⊥ {Y} | {T, A} in G[under B]) ∧ ({B} ⊥ {A, T} | {} in G[bar B]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {Y} | {} in G[bar B]))`

**Shape 23:** `Σ_{a, b} P(a | t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]` is valid if and only if any of these clauses holds:

1. `({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T])`
2. `(({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])))`
3. `(({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))`
4. `({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T,A,B]) ∧ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({A, B} ⊥ {Y} | {T} in G[under A,B]))`

**Shape 24:** `Σ_{a, b} P(a | t) P(y | a, b, t) [Σ_{t'} P(b | a, t') P(t')]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))`
2. `({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A])))`

**Shape 25:** `Σ_{a, b} P(a | t) P(y | b, t) [Σ_{t'} P(b | a, t') P(t')]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {Y} | {T} in G) ∨ ({B} ⊥ {T} | {A} in G))`
2. `({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G))`
3. `({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]) ∧ ({B} ⊥ {T} | {} in G[bar T,A]) ∧ ({T} ⊥ {A} | {} in G[bar A])`

**Shape 26:** `[Σ_{a, b} P(a) P(b) P(t | a, b) P(y | a, b, t)] / [Σ_{a, b, y'} P(a) P(b) P(t | a, b) P(y' | a, b, t)]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ (({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A, B} | {T} in G) ∨ ({A} ⊥ {T, Y} | {B} in G) ∨ ({B} ⊥ {T, Y} | {A} in G))`
2. `({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {B} in G) ∧ ({Y} ⊥ {B} | {T, A} in G)`
3. `({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {A} | {T, B} in G)`
4. `({B} ⊥ {Y} | {T} in G[bar T,B]) ∧ ({T} ⊥ {Y} | {B} in G[bar B; under T]) ∧ ({B} ⊥ {A} | {} in G[bar B]) ∧ ({B} ⊥ {T, Y} | {A} in G[under B])`
5. `({A} ⊥ {Y} | {T} in G[bar T,A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A])`

**Shape 27:** `[Σ_{a, b} P(a) P(b) P(t | a, b) P(y | a, t)] / [Σ_{a, b, y'} P(a) P(b) P(t | a, b) P(y' | a, t)]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ (({A} ⊥ {Y} | {T} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G))`
2. `({T} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])`

**Shape 28:** `Σ_{a} P(a | t) [[Σ_{b} P(b) P(t | a, b) P(y | a, b, t)] / [Σ_{b, y'} P(b) P(t | a, b) P(y' | a, b, t)]]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {} in G)`
2. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)`
3. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {T, Y} | {B} in G)`
4. `({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {A} | {B, T} in G)`
5. `({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {Y} | {T} in G[bar A,T])`

**Shape 29:** `Σ_{a} P(a | t) [[Σ_{b} P(b) P(t | a, b) P(y | b, t)] / [Σ_{b, y'} P(b) P(t | a, b) P(y' | b, t)]]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {A} | {B} in G))`
2. `({T} ⊥ {B} | {A} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ¬(T ∈ An(B) in G)`

**Shape 30:** `Σ_{a} P(a) [[Σ_{b} P(b | a) P(t | a, b, y) P(y | b)] / [Σ_{b, y'} P(b | a) P(t | a, b, y') P(y' | b)]]` is valid if and only if any of these clauses holds:

1. `({A} ⊥ {Y} | {B} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])`
2. `({A} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)`
3. `({T} ⊥ {A} | {B, Y} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {T} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])`
4. `({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ¬(T ∈ An(Y) in G)`

**Shape 31:** `Σ_{a} P(a) [[Σ_{b} P(b | a) P(t | b) P(y | a, b, t)] / [Σ_{b, y'} P(b | a) P(t | b) P(y' | a, b, t)]]` is valid if and only if any of these clauses holds:

1. `(({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {B} | {T, A} in G)) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])`
2. `({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`
3. `({T} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A, B} in G[under T])`
4. `({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {T, B} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])`

**Shape 32:** `Σ_{a} P(a) [[Σ_{b} P(b) P(t | a, b) P(y | a, b, t)] / [Σ_{b, y'} P(b) P(t | a, b) P(y' | a, b, t)]]` is valid if and only if any of these clauses holds:

1. `((({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G))) ∧ (({A} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T, A} in G) ∨ (({T} ⊥ {B} | {A} in G) ∧ ({A} ⊥ {Y} | {T, B} in G)))`
2. `({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {Y} | {T} in G[bar T,A])`

**Shape 33:** `Σ_{a} P(a) [[Σ_{b} P(b) P(t | a, b) P(y | b, t)] / [Σ_{b, y'} P(b) P(t | a, b) P(y' | b, t)]]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {Y} | {T} in G) ∨ ({A} ⊥ {T} | {B} in G))`
2. `({T} ⊥ {B} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])`

**Shape 34:** `Σ_{a} P(a) [[Σ_{b} P(b) P(t | a, y) P(y | a, b)] / [Σ_{b, y'} P(b) P(t | a, y') P(y' | a, b)]]` is valid if and only if any of these clauses holds:

1. `(({A} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {A} in G)) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))`
2. `({A} ⊥ {Y} | {B} in G) ∧ ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ (({A} ⊥ {T} | {Y} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))`

**Shape 35:** `Σ_{a, b} P(a) P(y | a, b, t) [Σ_{t'} P(b | a, t') P(t')]` is valid if and only if any of these clauses holds:

1. `((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G)) ∨ (({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T]))) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({Y} ⊥ {B} | {A, T} in G))`
2. `({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B, Y} | {T} in G)`
3. `({T} ⊥ {A} | {} in G) ∧ ({T} ⊥ {A, B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A, B} in G[under T])`

**Shape 36:** `Σ_{a, b} P(a) P(y | a, b, t) [Σ_{t'} P(b | t') P(t' | a)]` is valid if and only if any of these clauses holds:

1. `({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`
2. `({Y} ⊥ {B} | {T, A} in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[bar T])`
3. `({Y} ⊥ {A} | {T, B} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar T])`
4. `({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {A, B} | {} in G[bar T])`

**Shape 37:** `Σ_{a, b} P(a) P(y | b, t) [Σ_{t'} P(b | a, t') P(t')]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)`
2. `¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G) ∨ ({T} ⊥ {B} | {A} in G))`

**Shape 38:** `Σ_{a, b} P(a | t) P(y | b, t) [Σ_{t'} P(b | t') P(t' | a)]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({B} ⊥ {T} | {} in G))`
2. `({A} ⊥ {T} | {} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])`

**Shape 39:** `Σ_{a, b} P(a | t) P(y | a, b, t) [Σ_{t'} P(b | t') P(t' | a)]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {T, A} in G)`
2. `({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ (({T} ⊥ {A} | {} in G) ∨ ({T} ⊥ {B} | {} in G)) ∧ (({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {B} | {T} in G))`

**Shape 40:** `Σ_{a, b} P(a | t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {T, B} in G)`
2. `¬(T ∈ An(Y) in G[bar A]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])))`

**Shape 41:** `Σ_{a, b} P(a | b) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]` is valid if and only if this holds:

1. `({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (((({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {} in G))))`

**Shape 42:** `Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | a) P(y | a, b, t')]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {A, B} in G) ∧ ((({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))`
2. `({T} ⊥ {Y} | {} in G[bar T]) ∧ ((({T} ⊥ {B} | {A} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B} in G))) ∨ (({Y} ⊥ {B} | {A, T} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {} in G))))`

**Shape 43:** `Σ_{a, b} P(a | t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {A} | {T} in G[under A])) ∧ (({Y} ⊥ {B} | {A, T} in G) ∨ (({A} ⊥ {B} | {T} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {A, B} in G))))`
2. `¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B, T} in G) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({T} ⊥ {B} | {} in G))`

**Shape 44:** `Σ_{a, b} P(a | b) P(b | t) [Σ_{t'} P(t' | a) P(y | a, b, t')]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ (((({T} ⊥ {B} | {A} in G) ∨ ({T} ⊥ {Y} | {A, B} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ (({Y} ⊥ {A} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {} in G))))`
2. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {A, B} in G)`
3. `({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[bar T; under B]) ∧ ({T} ⊥ {Y} | {B} in G[bar T,B]) ∧ (({A} ⊥ {B} | {} in G) ∨ ({A} ⊥ {Y} | {B} in G[bar B])) ∧ ({B} ⊥ {T, A} | {} in G[bar B]) ∧ ({B} ⊥ {Y} | {T, A} in G[under B])`

**Shape 45:** `Σ_{a, b} P(a | b) P(b | t) [Σ_{t'} P(t' | a) P(y | b, t')]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`
2. `(({T} ⊥ {A} | {} in G) ∨ ({B} ⊥ {A} | {} in G)) ∧ (¬(T ∈ An(Y) in G[bar B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B]))`
3. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({B} ⊥ {Y} | {} in G)`
4. `¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({B} ⊥ {A} | {} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T} in G))`
5. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({B} ⊥ {Y} | {T} in G)`

**Shape 46:** `Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t' | b) P(y | a, t')]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`
2. `({T} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])))`

**Shape 47:** `Σ_{a, b} P(a | t) P(b | t) [Σ_{t'} P(t' | a) P(y | b, t')]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {A} | {} in G) ∧ ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G[bar B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))`
2. `({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`

**Shape 48:** `Σ_{a, b} P(a | t) P(y | a, b) [Σ_{t'} P(b | a, t') P(t')]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {} in G) ∨ (({A} ⊥ {Y} | {} in G) ∧ (({T} ⊥ {B} | {A} in G) ∨ ({B} ⊥ {Y} | {A} in G))))`
2. `({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ¬(T ∈ An(Y) in G[bar A])`

**Shape 49:** `Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | a, b) P(y | a, t')]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A, T} | {} in G) ∨ (({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)))`
2. `({Y} ⊥ {T} | {A} in G) ∧ ((¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T])))`

**Shape 50:** `Σ_{a, b} P(a | t) P(b) [Σ_{t'} P(t' | a) P(y | a, b, t')]` is valid if and only if any of these clauses holds:

1. `({Y} ⊥ {B} | {A, T} in G) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))`
2. `({Y} ⊥ {B} | {A, T} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])`
3. `(({Y} ⊥ {T} | {A, B} in G) ∨ ({T} ⊥ {B} | {A} in G)) ∧ ¬(T ∈ An(Y) in G) ∧ (({Y} ⊥ {A} | {B} in G) ∨ (({A} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {} in G)))`
4. `({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])`

**Shape 51:** `Σ_{a, b} P(a | t) [Σ_{t'} P(b | a, t') P(t') P(y | b, t')]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {B} | {T} in G) ∨ ({B} ⊥ {Y} | {T} in G))`
2. `¬(T ∈ An(Y) in G[bar A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {Y} | {B, T} in G)`

**Shape 52:** `Σ_{a, b} P(a | t) P(b) [Σ_{t'} P(t' | a, b) P(y | a, t')]` is valid if and only if any of these clauses holds:

1. `({Y} ⊥ {T} | {A} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`
2. `¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {} in G)) ∧ (({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G))`
3. `({T} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])`

**Shape 53:** `Σ_{a, b} P(a | b, t) P(b) [[P(t | a, b, y) P(y | b)] / [Σ_{y'} P(t | a, b, y') P(y' | b)]]` is valid if and only if any of these clauses holds:

1. `({A} ⊥ {T} | {B, Y} in G) ∧ ((({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)))`
2. `({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A, B} in G)`

**Shape 54:** `Σ_{a, b} P(a | b, t) P(b) [[P(t | b, y) P(y | a, b)] / [Σ_{y'} P(t | b, y') P(y' | a, b)]]` is valid if and only if this holds:

1. `((¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {T} in G))) ∧ (({T} ⊥ {A} | {B, Y} in G) ∨ ({A} ⊥ {Y} | {B} in G))`

**Shape 55:** `Σ_{a, b} P(a | t) P(b) [[P(t | a, b, y) P(y | b)] / [Σ_{y'} P(t | a, b, y') P(y' | b)]]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)`
2. `({T} ⊥ {A} | {B, Y} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])`
3. `({T} ⊥ {A} | {B, Y} in G) ∧ ({B} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`

**Shape 56:** `Σ_{a, b} P(a | b) P(b) [[P(t | a, b, y) P(y | b)] / [Σ_{y'} P(t | a, b, y') P(y' | b)]]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {A} | {B, Y} in G) ∧ ((¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))`
2. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)`

**Shape 57:** `Σ_{a, b} P(a) P(b) [[P(t | a, b, y) P(y | a)] / [Σ_{y'} P(t | a, b, y') P(y' | a)]]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {B} | {A, Y} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])`
2. `({T} ⊥ {B} | {A, Y} in G) ∧ ({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`
3. `({T} ⊥ {Y} | {A, B} in G) ∧ ¬(T ∈ An(Y) in G)`

**Shape 58:** `Σ_{a} P(a) [[Σ_{b} P(b | a) P(t | a, b, y) P(y | a)] / [Σ_{b, y'} P(b | a) P(t | a, b, y') P(y' | a)]]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)`
2. `({T} ⊥ {B} | {A, Y} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)))`

**Shape 59:** `Σ_{a} P(a) [[Σ_{b} P(b | y) P(t | a, b, y) P(y | a)] / [Σ_{b, y'} P(b | y') P(t | a, b, y') P(y' | a)]]` is valid if and only if any of these clauses holds:

1. `(({A} ⊥ {B} | {Y} in G) ∨ ({T} ⊥ {B} | {A, Y} in G)) ∧ ((({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[bar T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)))`
2. `({Y} ⊥ {T, A, B} | {} in G)`
3. `({A} ⊥ {B, Y} | {} in G[bar A]) ∧ ({A} ⊥ {T} | {B, Y} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A])`

**Shape 60:** `Σ_{a} P(a) [[Σ_{b} P(b) P(t | a, b, y) P(y | a)] / [Σ_{b, y'} P(b) P(t | a, b, y') P(y' | a)]]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)`
2. `({T} ⊥ {B} | {A, Y} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G)))`

**Shape 61:** `Σ_{a, b} P(a | t) P(b) [[P(t | b, y) P(y | a, b)] / [Σ_{y'} P(t | b, y') P(y' | a, b)]]` is valid if and only if any of these clauses holds:

1. `({A} ⊥ {Y} | {B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])`
2. `({T} ⊥ {A} | {B, Y} in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])`
3. `({T} ⊥ {A} | {B, Y} in G) ∧ ({B} ⊥ {Y} | {A, T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`
4. `({Y} ⊥ {T, A, B} | {} in G)`

**Shape 62:** `Σ_{a, b} P(a | b) P(b) [[P(t | b, y) P(y | a, b)] / [Σ_{y'} P(t | b, y') P(y' | a, b)]]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {B} in G)`
2. `({Y} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])`
3. `({Y} ⊥ {A} | {B} in G) ∧ (T ∈ An(B) in G) ∧ ({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`

**Shape 63:** `Σ_{a, b} P(a) P(b) [[P(t | a, y) P(y | a, b)] / [Σ_{y'} P(t | a, y') P(y' | a, b)]]` is valid if and only if any of these clauses holds:

1. `({B} ⊥ {Y} | {A} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))`
2. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G) ∧ (({A} ⊥ {B} | {} in G) ∨ ({A} ⊥ {Y} | {B} in G))`

**Shape 64:** `Σ_{a, b} P(a | b) P(b | t) [[P(t | a, b, y) P(y | a)] / [Σ_{y'} P(t | a, b, y') P(y' | a)]]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))`
2. `({T} ⊥ {B} | {A, Y} in G) ∧ ({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`
3. `({T} ⊥ {B} | {A, Y} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G))`
4. `({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G) ∧ (({T} ⊥ {B} | {A, Y} in G) ∨ ({B} ⊥ {Y} | {A} in G))`

**Shape 65:** `Σ_{a, b} P(a | b) P(b | t) [[P(t | a, y) P(y | a, b)] / [Σ_{y'} P(t | a, y') P(y' | a, b)]]` is valid if and only if any of these clauses holds:

1. `({T} ⊥ {Y} | {A} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ¬(T ∈ An(Y) in G)`
2. `({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])`
3. `({T} ⊥ {B} | {A, Y} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {T, B} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])`
4. `({B} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ¬(T ∈ An(A) in G)`

**Shape 66:** `Σ_{a, b} P(a | b, t) P(b) [[P(t | a, b, y) P(y | a)] / [Σ_{y'} P(t | a, b, y') P(y' | a)]]` is valid if and only if any of these clauses holds:

1. `({Y} ⊥ {B} | {A} in G) ∧ ((¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {T} in G)))`
2. `({T} ⊥ {B} | {A, Y} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A} | {T} in G))`
3. `({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {Y} | {} in G) ∨ ({T} ⊥ {A} | {B} in G))`

**Shape 67:** `Σ_{a, b} P(a | b, t) P(b) [[P(t | a, y) P(y | a, b)] / [Σ_{y'} P(t | a, y') P(y' | a, b)]]` is valid if and only if any of these clauses holds:

1. `(({T} ⊥ {B} | {A, Y} in G) ∨ (({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))) ∧ ((({T} ⊥ {Y} | {B} in G[under T]) ∧ ¬(T ∈ An(B) in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)))`
2. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B} in G))`

**Shape 68:** `Σ_{a} P(a) [[Σ_{b} P(b | a) P(t | a, y) P(y | b)] / [Σ_{b, y'} P(b | a) P(t | a, y') P(y' | b)]]` is valid if and only if any of these clauses holds:

1. `¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G)`
2. `({A} ⊥ {Y} | {B} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))`
3. `({T} ⊥ {A} | {Y} in G) ∧ (({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])`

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
