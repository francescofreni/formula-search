## Task: graphical criterion and derivation (conjecture)

The shape is

    F = $shape

with roles $roles (`t = T`, `y = Y`, then the summed roles). On each
evidence graph below, it is valid and the library does not return it.

Find a graphical criterion `C` such that, for every ADMG `G` and every
binding of the roles to distinct observed variables of `G`, `F` is valid
on `G` if and only if `C` holds. If you cannot find a necessary and sufficient one,
give a criterion that is sufficient (never true where `F` is invalid) and
covers as many valid cases as you can.

Evidence (graphs on which the formula was found valid and not returned by
the library, with the role variables substituted and the other variables
keeping their names; `valid` is the exact verdict):

$evidence

Previous criteria and their counterexamples (in a DAG `U..` is a hidden
common cause and `M..`/`W..` are intermediate variables):

$history

Tools: `shape_validity` (exact verdict of `F` on an ADMG you give, with
the role variables `T, Y, A, B` among its nodes), `evaluate_criterion`
(your criterion and the verdicts on a list of ADMGs), and `d_separated`
(m-separation). Run examples: small graphs, edges added one at a time,
bidirected edges, paths through extra variables.

Answer with:

- `criterion`: the criterion as a JSON string in the language above;
- `kind`: `necessary_and_sufficient` or `sufficient`, what you claim;
- `derivations`: for each case of the criterion (disjunct), the steps that
  derive `F` from `P(y | do(t))`: each step names its rule (do-calculus
  rule 1, 2 or 3, total probability, sum to one, refactorization,
  conditional independence) and the m-separation it uses, which must be an
  atom of the criterion or follow from them;
- `counterexamples`: for each way the criterion can fail, how to build a
  model on any graph where it fails (for example along an m-connecting
  path, with hidden variables for bidirected edges) with `F` different
  from `P(y | do(t))`;
- `rationale`.
