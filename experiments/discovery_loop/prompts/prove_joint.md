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

`H` (`GraphCond.PrunedJoint`) says that, after removing variables from the summed
roles one at a time, one of two cases holds. A variable of the `i`-th
summed role may be removed when `D i` holds, where the last role is that
variable and the other roles are the remaining sets. By
`GraphCond.PrunedJoint` a part `S` of one role and a part `S'` of the other
may also leave together, any number of times: they satisfy `WJ`, and the
variables of the role named in `OJ` can be removed one at a time down to the
empty set (`Emptied`). The two cases are

1. `C` holds, read with sets;
2. one of the steps `GraphCond.viaWhole` or `GraphCond.viaEmptied` applies:
   the independences `W_i`, or `Emptied O_i`, make the bound formula take the value of a simpler
   formula, whose roles are unions of the sets at hand (for `via` after a
   part `S` of one role became a role of its own), and the exact condition
   of that formula holds.

The simpler formulas are

$targets

Read these files; do not change them:

- `code/lean/IdTheory/SetFormula.lean`: `SetFormula`, `Formula.bindSets`,
  `Crit.HoldsSets`, `remove`, `isolateRole`, `Crit.Pruned`, `Binding` and
  the statements;
- `code/lean/IdTheory/SetCancel.lean`: `isolateSet`, `GraphCond.or`,
  `GraphCond.Pruned`, and `SetVia.lean`: `regroup`, `GraphCond.via`,
  `GraphCond.viaWhole`, and `SetJoint.lean`: `Emptied`,
  `GraphCond.viaEmptied`, `isolateTwo`, `GraphCond.PrunedJoint`, and, when
  `WJ` is a `GraphCond`, `SetPart.lean`: `GraphCond.somePart` (some part of a
  role satisfies a criterion), and `SetJointPart.lean`:
  `GraphCond.PrunedJointBy` (`GraphCond.PrunedJoint` with such a `WJ`);
- the other files of `code/lean/IdTheory/`: `Basic.lean` (models, `marg`,
  `cond`, `doJoint`), `DoCalculus.lean` (`DSep` by moralization, `bar`,
  `under`, the hypothesis `DoCalculus` with Pearl's three rules, already
  stated for sets), `Route.lean` (probability lemmas; its derivations are
  for single variables), `Models.lean`, `Formula.lean`, `Criterion.lean`;
- `$single`: the accepted proof of the same direction for single
  variables. Adapt it: copy its lemmas and generalize them to sets;
- the accepted proofs of the simpler formulas listed above. Copy what you
  need: they cannot be imported.

The proof must hold for every DAG and for sets of any size, so it is
symbolic. The statement for ADMGs follows from yours automatically.

For necessity, `code/lean/Proofs/SetShape14/Necessary.lean` (short) and
`code/lean/Proofs/SetShape06/Necessary.lean` are accepted proofs of the same
kind of statement for other formulas; any other
`code/lean/Proofs/SetShape*/Necessary.lean` that exists is one too. Their
general facts (the Markov property of a graph, removal of variables,
induction over removals, models on subgraphs, witness models along a path)
can be copied and adapted; do not prove them again from scratch.
`code/lean/IdTheory/SetNecessity.lean` (namespace `IdTheory.SetTools`) holds
such facts ready for use: reachability, `markov`, removals, polynomial
families of models, and `Binary.complete`: d-separation is complete for
binary models. To use it, list `IdTheory.SetNecessity` in `imports`; this is
the only import allowed besides Mathlib.

Suggested structure:

- *Removal does not change the formula.* If `D i` holds for a variable, the
  independences it states make the bound formula take the same value with
  and without that variable, on every model on the graph (Rule 1 of the
  do-calculus with no intervention is the global Markov property).
- *A joint removal does not change the formula.*
$joint_argument
- *Sufficiency.* For a step show that `W_i` makes the formula take the value of
  the simpler formula, and use that this one is valid under its condition. Then
  induction on `GraphCond.PrunedJoint`: the base case is the
  derivation of the single-variable proof with sets, the step is the lemma
  above.
- *Necessity.* Induction on the number of summed variables. It is enough to
  show: if the formula is valid, then `C` or a step holds for the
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
