# Lean proofs of identifying formulas

HiProF checks a formula numerically, on linear Gaussian models. This package
turns a formula that passed into a theorem: a Lean 4 file, checked by Lean,
which proves that the formula equals the causal query in every causal model
on the graph with finite value types and a positive observed law.

```python
from formula_search.lean import LeanProject, certify

result = certify(
    "Z -> X; Z -> Y; X -> M; M -> Y; X -> Y",
    "p(Y | do(X))",
    "sum_{Z,M}{p(Z) p(M|X) p(Y|X,M,Z)}",
    project=LeanProject.find(),
)
result.status   # 'verified'
result.method   # 'deterministic'
result.lean     # the Lean file
```

```bash
python -m formula_search.lean \
    --graph "X -> M; M -> Y; X <-> Y" --query "p(Y | do(X))" \
    --formula "sum_{M}{p(M|X) sum_{X'}{p(Y|X',M) p(X')}}" --out front_door.lean
```

## How it works

1. **Translate** (`ir.py`, no search). The formula becomes a term of
   `DoCalc.Expr`, the formula type of
   [PearlDoCalculus](https://github.com/Johaan70/PearlDoCalculus), and the
   graph a `DAG (Fin n)`, with one latent root per bidirected edge.
2. **Enumerate candidates** (`search.py`, `simplify.py`). Try the original
   expression first. Only generate rewritten forms if needed. The original
   unversioned term and the remaining candidates each get a separate budget
   (shared across the rewrites). See [below](#simplifying-first).
3. **Derive each candidate** (`search.py`, no model). Its shape gives the
   rules of probability: a sum is a marginalization, a product the chain rule,
   a quotient or `icd` conditioning, and a sum with a weight an average. Only
   the steps of do-calculus between them are searched, breadth first, in a
   fixed order.
4. **Write** (`emit.py`). The derivation becomes one `have` line per step,
   whose side conditions (d-separation, disjointness) Lean decides.
5. **Check** (`checker.py`). Lean compiles the file. It is accepted only if
   Lean reports no error and `formula_identifies` depends on no axiom beyond
   Lean's three standard ones.
6. **Fall back** (`llm.py`, optional). If the search finds nothing, a language
   model writes the tactic proof, sees Lean's errors, and tries again. It
   fills in a fixed statement and may not declare anything.

Lean is the only judge. A mistake in the search or by the model can lose a
proof, but cannot certify a wrong formula.

## Simplifying first

`direct` and `rewrite` describe which candidate succeeded in one deterministic
search. `find_simplified` now returns an explicit identity witness for
zero-rewrite successes. Use `find_proof(..., rewrites_only=True)` to reproduce
the historical simplified-only benchmark. Pass `generalize=True` to `certify` to
abstract the graph edges and expose the d-separation premises in Lean.
For a saved search, the [discovery CLI](../../../experiments/discovery_loop/README.md#certify-a-saved-run)
can first reuse a theorem in the archive.

The search needs every part of the formula to equal a causal query. In

```
sum_{B}{p(B) icd_{T|B}{sum_{A}{p(A) p(T,Y|A,B)}}}      A -> Y; B -> A; B -> T; T -> Y
```

the inner sum equals none: it is `p(T | B)` times a back-door formula, and
the division cancels `p(T | B)`. The simplifier removes such detours with a
fixed list of rewritings, applied innermost first until nothing changes:

- Rule 1 drops a conditioning variable that the graph separates from the
  outputs of its term, `p(T | A, B) = p(T | B)`;
- the chain rule splits a joint term, `p(T, Y | A, B) = p(Y | A, B, T)
  p(T | A, B)`, in a topological order of the graph;
- a summed variable that one term alone outputs is summed out,
  `sum_{W}{p(A, W | C)} = p(A | C)`;
- a sum moves inside another sum, and a factor out of a sum that it does
  not depend on;
- a divisor cancels, `(a b) / b = a`.

The search also tries joining compatible factors within one scope, then
splitting in topological order. For instance, it can join
`p(Y|A,B) p(T|Y,A,B)` into `p(T,Y|A,B)` before splitting off `p(T|A,B)`.
The reverse step uses the symmetry of an existing Lean chain-rule proof.
This is a greedy regrouping pass; it does not enumerate all factorizations.

If those candidates fail, `eliminate` tries variable elimination on the
rewrites and the original expression. It combines disjoint nested sums
only when moving factors inside cannot capture a free variable. It tries
indices in order of increasing scope (the number of variables read by
their factors), breaking ties by name. It joins the factors reading an
index by the chain rule, using Rule 1 to insert missing observations
only when the graph permits, then marginalizes that index. For example,
`Σ_A p(A) Σ_B p(B|A) p(Y|B)` reduces to `Σ_B p(B) p(Y|B)` and then `p(Y)`.
The causal solver still has to prove the resulting expression identifies
the query. Every step uses the existing Lean equalities and is included
in the Markdown derivation. The order is greedy and can miss proofs.

Here the formula becomes `sum_{A}{p(A) p(Y|A,T)}`, which the search proves.
The Lean file then has two parts: `derives_simple`, the derivation of the
simpler formula, and the proof that the two formulas are equal, one line
per rewriting.

## Copies in one scope

`sum_{M,X',Z,Z'}{p(X',Z) p(Z'|X') p(M|X,Z') p(Y|X,M,Z)}` reads `Z` and its
copy `Z'` in one scope, wherever the sums are placed, and `DoCalc.Expr`
has one value for each variable. `versions.lean` adds formulas whose terms
say which *version* of each variable they read: version 0 is the variable
and version `k` its `k`-th copy. They are the type `VExpr`, with the value
`veval`, and every derivation of the library holds at any choice of
versions (`veval_lift`).

A formula that needs versions is stated as a `VExpr`, and the theorem reads
the query at version 0:

```lean
theorem formula_identifies (M : G.CausalModel α) (hpos : ∀ a, M.marginal Uᶜ a ≠ 0)
    (σ : ∀ p : Fin 4 × ℕ, α p.1) :
    CausalLean.veval M formula σ = eval M query (fun v => σ (v, 0))
```

Its proof is the simplifier's: in `Z -> X; Z -> Y; X -> M; M -> Y`, Rule 1
turns `p(M | X, Z')` into `p(M | X)`, then `Z'` and `X'` are summed out, and
what is left, `sum_{M,Z}{p(M|X) p(Y|M,Z) p(Z)}`, has no copy.
`from_hiprof(formula, versions=True)` states any formula with copies in
this way.

## Outcomes

| `status` | meaning |
| --- | --- |
| `verified` | Lean accepted the proof (`method` says who wrote it) |
| `unchecked` | a proof was written, but no Lean project was given |
| `unproved` | no proof was found or accepted |
| `unsupported` | the formula has no term in the Lean formula language |

`unproved` does **not** mean the formula is invalid. Neither search is
complete, and the Lean library cannot refute a formula.

## Setup

Lean is needed only to check proofs; translating, searching, and writing
work without it.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y
git clone https://github.com/Johaan70/PearlDoCalculus
cd PearlDoCalculus && git checkout v4.437        # commit 915fe5b, Lean 4.33.0
lake exe cache get                               # Mathlib, about 7 GB
lake build PearlDoCalculus.Formula.Simplify PearlDoCalculus.Computable.DSep
export PEARL_DOCALCULUS_DIR=$PWD
```

The first check takes about half a minute, later ones a few seconds. The
tests that need Lean are skipped without `PEARL_DOCALCULUS_DIR`.

The fallback uses the providers of `formula_search.agentic`:

```bash
python -m formula_search.lean ... --provider openrouter --model <model>
```

## Coverage

`experiments/lean_proofs/coverage.py` runs the deterministic search on three
sets of formulas, with HiProF as the reference, and lets Lean check every
proof (December 2026):

| formulas | valid | proved, and accepted by Lean | proofs of invalid formulas |
| --- | ---: | ---: | ---: |
| ID, equivalent queries, templates, derivation search, and library, on the curated tasks and 15 random ones | 2221 | 2221 | 0 of 706 |
| logged by the post-training runs, on 49 graphs | 165 | 165 | none invalid |
| the 15 one-step formulas, on the four variants of the four-node DAG | 27 | 27 | 0 of 33 |

Four of these proofs come from the simplifier: two template formulas with a
detour through a quotient, and the one-step formula with two versions of
`Z` in one scope, on two graphs. All the others follow the formula as
written. A search takes milliseconds on small graphs and at most a few
seconds; Lean takes 2 to 10 seconds a proof, and up to a minute on graphs
of eleven or twelve vertices, latents included.

The simplifier and the versions are needed by four formulas only, so they
were also tried alone on the same three sets, and Lean checked every proof
(`--route simplify` and `--route versions --lean 100000`):

| route | valid formulas | proved, and accepted by Lean | proofs of invalid formulas |
| --- | ---: | ---: | ---: |
| simplified forms only | 2413 | 2324 | 0 of 739 |
| every copy kept as a version | 1496 | 1496 | 0 of 361 |

The 89 valid formulas without a proof on the first route have no simpler
form, so only the formula as written could be searched, and the normal
search proves them. Lean took 13 seconds a proof on average on the first
route, and 6 on the second.

The fallback was tried by hand on three formulas, with a language model
given the prompt of `llm.py` and no access to Lean: the front-door formula, a
formula with an extra conditioning variable, and the first of the two
template formulas above. Lean accepted all three proofs at the first
attempt.

## What is trusted

- Lean's kernel, Mathlib, and PearlDoCalculus with its soundness theorem
  `derives_sound`.
- `support.lean`, a few lemmas proved from the library and included in
  every file, so Lean checks them each time.
- `versions.lean`, included in the files that use it and proved in the same
  way. For a formula stated with versions, the meaning of the statement
  rests on its definitions of `VExpr` and `veval`, about twenty lines.
- The statement: that `G`, `query`, and `formula` in the file are the graph,
  the query, and the formula that were meant. They are a few lines at the
  top of the file, with the names of the variables in a comment.

Nothing else is trusted: not the search, not the simplifier, not the model,
not this package's do-calculus.

## Limits

- **Finite, positive models.** The theorem is about discrete variables with
  a positive observed law, not about the linear Gaussian models of HiProF.
- **No refutation.** An invalid formula gets no proof, and no proof of
  invalidity either.
- **Copies.** `sum` in `DoCalc.Expr` rebinds a variable by name. A flat sum
  such as `sum_{M,X'}{p(M|X) p(X') p(Y|M,X')}` is stated in the equal nested
  form `sum_{M}{p(M|X) sum_{X'}{p(X') p(Y|M,X')}}`, written in a comment in
  the file; that step of the translation is not checked by Lean. Only a
  formula that has no such form is stated with versions, and the fallback
  does not cover it.
- **Observational formulas only**, with `int` read as `sum`.
- **Not complete.** The search follows the shape of the formula, and the
  simplifier has a fixed list of rewritings, so a valid formula can still
  be left without a proof, and to the fallback. None of the formulas above
  is, but all of them come from this repository's own generators and runs.
