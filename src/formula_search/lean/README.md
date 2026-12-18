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
2. **Search** (`search.py`, no model). The shape of the formula gives the
   rules of probability: a sum is a marginalization, a product the chain rule,
   a quotient or `icd` conditioning, and a sum with a weight an average. Only
   the steps of do-calculus between them are searched, breadth first, in a
   fixed order.
3. **Write** (`emit.py`). The derivation becomes one `have` line per step,
   whose side conditions (d-separation, disjointness) Lean decides.
4. **Check** (`checker.py`). Lean compiles the file. It is accepted only if
   Lean reports no error and `formula_identifies` depends on no axiom beyond
   Lean's three standard ones.
5. **Fall back** (`llm.py`, optional). If the search finds nothing, a language
   model writes the tactic proof, sees Lean's errors, and tries again. It
   fills in a fixed statement and may not declare anything.

Lean is the only judge. A mistake in the search or by the model can lose a
proof, but cannot certify a wrong formula.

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
| ID, equivalent queries, templates, derivation search, and library, on the curated tasks and 15 random ones | 2221 | 2219 | 0 of 706 |
| logged by the post-training runs, on 49 graphs | 165 | 165 | none invalid |
| the 15 one-step formulas, on the four variants of the four-node DAG | 27 | 25 | 0 of 33 |

The two template formulas without a proof need a derivation that does not
follow the formula. The two one-step cases are one formula that is
`unsupported` (see the limits). A search takes milliseconds on small graphs
and at most a few seconds; Lean takes 2 to 10 seconds a proof, and up to a
minute on graphs of eleven or twelve vertices, latents included.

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
- The statement: that `G`, `query`, and `formula` in the file are the graph,
  the query, and the formula that were meant. They are a few lines at the
  top of the file, with the names of the variables in a comment.

Nothing else is trusted: not the search, not the model, not this package's
do-calculus.

## Limits

- **Finite, positive models.** The theorem is about discrete variables with
  a positive observed law, not about the linear Gaussian models of HiProF.
- **No refutation.** An invalid formula gets no proof, and no proof of
  invalidity either.
- **Two versions of a variable in one scope.** `sum` in `DoCalc.Expr`
  rebinds a variable by name. A flat sum such as
  `sum_{M,X'}{p(M|X) p(X') p(Y|M,X')}` is stated in the equal nested form
  `sum_{M}{p(M|X) sum_{X'}{p(X') p(Y|M,X')}}`, written in a comment in the
  file. A formula whose factors force two versions into one scope, such as
  `sum_{X',Z,Z'}{p(X',Z) p(Z'|X') ...}`, is `unsupported`.
- **Observational formulas only**, with `int` read as `sum`.
- **Derivations that follow the formula.** The search rewrites the formula
  in two ways only: it moves out of a sum what does not depend on its
  variables, and it nests a sum over two or three variables. A valid formula
  that needs another rearrangement, such as
  `sum_{B}{p(B) icd_{T|B}{sum_{A}{p(A) p(T,Y|A,B)}}}` in
  `A -> Y; B -> A; B -> T; T -> Y`, is left to the fallback.
