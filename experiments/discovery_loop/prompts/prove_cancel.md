## Task: Lean proof of $direction for sets of variables

The criterion of this shape was proved necessary and sufficient when each
summed role is **one** variable. Prove the $direction for the version in
which the summed roles are finite, disjoint, possibly empty **sets** of
variables, in Lean 4 with Mathlib. The trusted statement file is

```lean
$header
-- your proof body goes here
$footer
```

So you write the body: a `theorem $direction : $statement F H := ...`
(plus any lemmas before it) inside the namespace. `$statement` is defined in
`$statement_file`:

$statement_doc

`H` (`GraphCond.Pruned`) says that, after removing variables from the summed
roles one at a time, one of the cases below holds. A variable of the `i`-th
summed role may be removed when `D i` holds, where the last role is that
variable and the other roles are the remaining sets. The cases are

1. `C` holds, read with sets;
2. *cancel*: some part `S` of the role satisfies `W` (its last role is `S`):
   the treatment factor of the ratio reads only `S` from that role, so the
   ratio is an average over `S` of the outcome factor, itself averaged over
   the rest of the role given `S`. `Cancels` simplifies this outcome factor
   alone, one variable at a time, by `D₁` (while it depends on the
   treatment) and `D₂` (after the treatment has left it by `L`). When `S` is
   used up, the average over `S` is trivial, the treatment factor cancels,
   and the bound formula takes the value of a simpler formula with the exact
   condition `E₁.pruned DE₁` or `E₂.pruned DE₂` (named `H_E1`, `H_E2` when it has
   steps of its own): $cancel_formula
$steps
Read these files; do not change them:

- `$lean_dir/IdTheory/SetFormula.lean`: `SetFormula`, `Formula.bindSets`,
  `Crit.HoldsSets`, `remove`, `isolateRole`, `Crit.Pruned`, `Binding` and
  the statements;
- `$lean_dir/IdTheory/SetCancel.lean`: `isolateSet`, `GraphCond.or`,
  `Cancels`, `GraphCond.cancel`, `GraphCond.Pruned`;
- the other files of `$lean_dir/IdTheory/`: `Basic.lean` (models, `marg`,
  `cond`, `doJoint`), `DoCalculus.lean` (`DSep` by moralization, `bar`,
  `under`, the hypothesis `DoCalculus` with Pearl's three rules, already
  stated for sets), `Route.lean` (probability lemmas; its derivations are
  for single variables), `Models.lean`, `Formula.lean`, `Criterion.lean`;
- `$lean_dir/Proofs/Shape*/`: single-variable examples. Match the formula
  and criterion before adapting a proof. Shape numbers differ across runs;
- $cancel_proof: the accepted single-variable proofs for the simpler
  formulas.

The proof must hold for every DAG and for sets of any size, so it is
symbolic. The statement for ADMGs follows from yours automatically.

For necessity, `$lean_dir/Proofs/SetShape14/Necessary.lean` (short) and
`$lean_dir/Proofs/SetShape06/Necessary.lean` are accepted proofs of the same
kind of statement for other formulas; any other
`$lean_dir/Proofs/SetShape*/Necessary.lean` that exists is one too. Their
general facts (the Markov property of a graph, removal of variables,
induction over removals, models on subgraphs, witness models along a path)
can be copied and adapted; do not prove them again from scratch.
`$lean_dir/IdTheory/SetNecessity.lean` (namespace `IdTheory.SetTools`) holds
such facts ready for use: reachability, `markov`, removals, polynomial
families of models, and `Binary.complete`: d-separation is complete for
binary models. To use it, list `IdTheory.SetNecessity` in `imports`; this is
the only import allowed besides Mathlib.

Suggested structure:

- *Removal does not change the formula.* If `D i` holds for a variable, the
  independences it states make the bound formula take the same value with
  and without that variable, on every model on the graph (Rule 1 of the
  do-calculus with no intervention is the global Markov property).
- *Sufficiency.* In the cancel case show by induction on `Cancels` that the
  simplified outcome factor keeps its value, that the formula then takes the
  value of the simpler formula, and prove that one valid under its
  condition. Then induction on `GraphCond.Pruned`: the base case is the
  derivation of the single-variable proof with sets, the step is the lemma
  above.
- *Necessity.* Induction on the number of summed variables. It is enough to
  show: if the formula is valid, then `C` or the cancel case holds for the
  sets, or some variable can be removed by `D`. If one can be removed, the formula stays
  valid by the lemma above. Validity covers every choice of finite value
  spaces, including one-element spaces, which delete a variable from the
  graph and from the formula. Beware that a path can be opened by several
  variables of a set together, so the single-variable theorem does not
  suffice by itself. `DoCalculusAll` is not a hypothesis of necessity: what
  you need of the Markov property must be proved.

What is known about this condition:

$conjecture

It was compared with exact validity on many thousands of graphs with up to
three variables in a set and had no error, so it is very likely true. If
you find that the statement is false, say so in `notes` with an explicit
graph and binding instead of forcing a proof.

Previous attempts and the checker's messages:

$history

Starting point:

$start

Check your body with

    $check_command

which assembles the file as above and compiles it (it may take minutes).
Banned: `sorry`, `admit`, `axiom`, `native_decide` (reported as flagged),
`implemented_by`, `extern`, `opaque`, `unsafe`, macros, syntax, notation,
`set_option` other than heartbeats and recursion depth, `import` in the
body (list extra Mathlib imports in `imports`).

Write your final proof body to `proof_body.lean` in your working directory,
even if it is partial: then the next attempt continues from it. When that
file exists it is the body that is checked, and `body` in your answer may
be empty.

Answer with `imports` (extra Mathlib modules), `body` (the full proof body,
or empty when it is in `proof_body.lean`), and `notes` (what is proved, and
what is missing if you could not finish).
