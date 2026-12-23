## Task: Lean proof of $direction

Prove, in Lean 4 with Mathlib, the $direction of the criterion for the
shape. The trusted statement file is

```lean
$header
-- your proof body goes here
$footer
```

So you write the body: a `theorem $direction : $statement F C := ...`
(plus any lemmas before it) inside the namespace. `$statement` is defined
in `$statement_file`:

$statement_doc

The framework (read it; do not change it) is in `code/lean/IdTheory/`:

- `Basic.lean`: models, interventions (`doJoint`), `marg`, `cond`,
  `Term.eval`, `Valid`, `ValidAll`, `Term.map`;
- `DoCalculus.lean`: `ancestors`, `DSep` (moralization; `DSep.symm`),
  `bar`, `under`, `Acyclic`, the hypothesis `DoCalculus` (Pearl's three
  rules) and `DoCalculusAll`;
- `Route.lean`: derivations as `Step`s on normal forms and their soundness
  (`Certifies`, `Certifies.validAll`), plus probability lemmas;
- `Models.lean`: models with rational tables (`RatModel`) and
  `not_validAll_of_rat`, to refute validity with one explicit model;
- `Formula.lean`: when `F` has the type `Formula`, its definition: the
  value `Formula.eval` of conditionals, products, sums and ratios (a sum
  over a role rebinds it, so a copy `t'` is a sum over role 0), the
  unfolding lemmas `eval_prob`, `eval_mul`, `eval_sum`, `eval_div`,
  `Formula.Valid`, `Formula.ValidAll`, `Formula.not_validAll_of_rat`, and
  `eval_ofTerm`, which relates it to `Term`. The derivations of
  `Route.lean` are for `Term`, but its lemmas on `marg`, `cond` and
  `doJoint` apply to any formula;
- `Criterion.lean`: `Crit`, `Crit.Holds`, `Mut.graph`, `roleSet` and simp
  lemmas;
- `code/lean/calibration/backdoor_sufficient.lean`: a worked example (the
  back-door criterion, sufficiency) in this style, and
  `nested_backdoor_sufficient.lean`, the same for a `Formula`.

The proof must hold for every DAG of any size, so it is symbolic: no
enumeration of graphs. Hidden variables need no separate treatment: the
statement covers DAGs in which nodes other than the roles are hidden, and
the corresponding theorem for ADMGs (`Sufficient.mixed`,
`Necessary.mixed` in `code/lean/IdTheory/Mixed.lean`) follows from yours
automatically. The criterion and its derivation from the
conjecture step:

$conjecture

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

Write your final proof body to `proof_body.lean` in your working
directory. When that file exists it is the body that is checked, and
`body` in your answer may be empty; long proofs must use the file.

Answer with `imports` (extra Mathlib modules), `body` (the full proof
body, or empty when it is in `proof_body.lean`), and `notes` (what is
proved, and what is missing if you could not finish).
