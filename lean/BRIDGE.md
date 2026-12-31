# Checking IdTheory with PearlDoCalculus

`Bridge.lean` proves `IdTheory.Bridge.doCalculusAll : IdTheory.DoCalculusAll`.
This covers all three rules for arbitrary finite graphs, cardinalities,
positive tables and disjoint sets in the original statement. The proof
uses `propext`, `Classical.choice` and `Quot.sound`.

* `BridgeGraph.lean` relates parent sets to edges and preserves both graph
  cuts and ancestry. It proves the direction needed for the rules: separation
  by IdTheory's moralization implies path d-separation. The Bayes-ball
  invariant keeps track of a reachable parent at a conditioned collider.
* `BridgeModel.lean` converts real CPTs to PMFs. It uses the assignment
  already quantified in each rule to extend parent assignments. Locality
  proves the kernel factors agree. The proof transports the intervened
  joint law, marginals and conditionals through `ENNReal.toReal`.
* `Bridge.lean` applies `DoCalc.eval_rule1`, `eval_rule2` and `eval_rule3`
  with all vertices observed for the purpose of the positivity hypothesis.
  The graph may still contain hidden vertices; IdTheory requires positivity
  at every local table, including hidden vertices.

## Build

Use [the certifier setup](../src/formula_search/lean/README.md#setup)
with PearlDoCalculus v4.437, Lean 4.33.0, Mathlib cache and Elan on `PATH`.
From the repository root:

```bash
export PEARL_DOCALCULUS_DIR="$(realpath ../lean-formula-trial/PearlDoCalculus)"
JOBS=3 bash lean/bridge.sh
```

The default build checks the bridge and the scalar and set sufficiency
files. For a quick build, pass the desired modules in dependency order:

```bash
bash lean/bridge.sh IdTheory/Basic IdTheory/DoCalculus IdTheory/Models \
  IdTheory/Criterion IdTheory/Mixed IdTheory/Route IdTheory IdTheory/Formula \
  BridgeGraph BridgeModel Bridge Proofs/Shape14/Sufficient
```

The original Lake project remains on 4.37.0-rc2. The script copies sources
to `lean/.lake/pearl` and translates one Mathlib import and three renamed
`if` lemmas there. It checks `grounded := sufficient Bridge.doCalculusAll`
for each shape in a separate module, because set and scalar proofs share
names. Rebuild after changing sources. No network calls or language models
are needed once the prerequisites are built.

To recheck a saved certificate, set `FILE` to its absolute path and run:

```bash
export LEAN_PATH="$PWD/lean/.lake/pearl"
(cd "$PEARL_DOCALCULUS_DIR" && lake env lean "$FILE")
```

## Scope

The offline matcher currently instantiates scalar templates with up to
two auxiliary roles. It checks product reorderings by equality in Lean.
The input translation, including merging adjacent disjoint sums, remains
part of the statement to review. Both concrete routes expand each bidirected
edge to one hidden parent. The archived DAG theorem applies directly to
this expansion. No equivalence between this expansion and the maximal
clique expansion of `IdTheory.MixedGraph` is assumed or proved.

The archive gives arbitrary-size theorems for its templates. The separate
proof finder can also emit a sufficient theorem for a fixed vertex set
with the edges left symbolic. Its search remains incomplete.

## Benchmark

```bash
.venv/bin/python -m experiments.lean_proofs.shapes \
  --seed 42 --jobs 4 --lean --out lean/.lake/benchmark.json
```

For each scalar shape the script samples a criterion-positive DAG and an
ADMG with one bidirected edge. It records the concrete edges. `original`,
`reversed` (product order) and `joined` (reverse chain rule where possible)
measure discovery of a derivation in Python. `archive` counts actual Lean
checks of the original statements. The variants test search sensitivity.
They are not additional independent graphs or checked archive certificates.

Before variable elimination, the [seed 42 run](../experiments/lean_proofs/seed42.json) had 119 direct
derivations, 12 after rewriting and one miss on the original expressions.
Lean checked all 132 archive instances. The miss was Shape 49 on
`A → Y → B → T`. The [example](../experiments/lean_proofs/example.json)
contains this formula and a direct solution for the same query:

```bash
.venv/bin/python -m experiments.discovery_loop certify \
  --json experiments/lean_proofs/example.json --out "lean/.lake/example-$(date +%s)"
```

Add `--no-archive` to check Shape 49 by variable elimination instead.
With elimination, seeds 42 and 43 yielded 119 + 118 direct and 13 + 14
rewritten proofs. All 264 sampled instances (261 distinct graph–shape
pairs) passed Lean via `certify(..., generalize=True, project=project)`
without archive lookup. This check is separate from `shapes --lean`,
which checks the archived specializations. The four previously missed
instances are regression cases in `experiments/tests/test_certificates.py`.
