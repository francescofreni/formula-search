# From a saved search to a proved identification procedure

The discovery loop reads saved search results. Only `conjecture` and `prove`
call a model. They use the Codex CLI and the optional `.[discovery]` dependencies.
Sign in with ChatGPT using `codex login`. [DiscoveryCodex](../../src/discovery/codex.py)
uses the [shared model connector](../../src/formula_search/agentic/providers.py)
with role-specific schemas, tools and audit logs. The discovery loop keeps
its own `--model` and `--effort` options. Each call records usage across
all attempts, including failed retries when Codex reports token counts.

## Bundled procedures

The default baseline for both distance and functional novelty is the original
nine procedures. Expanded distance scoring adds [66 set procedures](../../src/discovery/loop/exact_sets.jsonl).
Each summed role can hold a nonempty set of observed variables.

Run `.venv/bin/python -m experiments.discovery_loop.import_sets` to rebuild
the bundled records from [the local proofs](../../lean/Proofs/). The importer
checks that the declarations and theorem statements match in both directions.
Run `lake build Proofs` inside `lean/` to check the proofs themselves.
The [paper experiments](../linear_id_nontrivial/README.md) also export the
earlier scalar libraries and the individual set conditions.

## Certify a saved run

After [building the bridge](../../lean/BRIDGE.md), run from the repository root:

```bash
export PEARL_DOCALCULUS_DIR="$(realpath ../lean-formula-trial/PearlDoCalculus)"
.venv/bin/python -m experiments.discovery_loop certify \
  --json "$SEARCH" --out "$R/certificates"
```

This offline step accepts a saved `config.problem` and `verified_formulas`,
including formulas outside the discovery table grammar. Use a fresh output
directory. Open `proofs.md` for the run index. Each `verified` row in
`certificates.json` links a Lean file (`file`) and its Markdown proof (`proof`).
The explanation follows the proof tree, including intermediate equalities,
graph cuts and separation tests. For archive applications it proves the
concrete instance using a named theorem, shows a sufficient branch and links
the full general Lean proof. It does not translate the internals of that
general lemma into prose. Lean checks the certificate; the human-readable
rendering is generated locally without a model. Unproved or unsupported
rows retain diagnostics and have no proof files.

The route records which proof succeeded:

* `archive`: match one of 66 scalar shapes and check its criterion and the
  submitted expression in Lean. The certificate uses positive local tables.
* `direct`: the original candidate succeeded with zero simplifier rewrites.
* `rewrite`: the same solver used an equivalent expression or lowered copies.

The last two routes use positive observed marginals. `--no-archive` requests
these routes exclusively. Both emit a theorem `generalizes` over DAGs with
the same numbered vertices, followed by the concrete proof. For scalar
queries with up to seven observed vertices, `candidate` also gives the
graphical premises in discovery's JSON language. It includes its own role
binding, which can differ from the ordering in `shapes.json`. These are
Python translations of sufficient premises, checked on the input graph.
They are not proofs of necessity or permission to augment the library.
Continue to use the two-direction procedure below for new library entries.

## Prepare the cases offline

Tables are built only for shapes in functionally novel classes. For older
runs or shape files, the same filter runs on read. Unchecked submissions
keep their original index and reason in `skipped.json`.

From the repository root, set `SEARCH` to one saved pipeline result. Use a
fresh directory for each run. If you already have tables, point `TABLES` to
that directory and skip the first Python command. Saved JSON from either
agent CLI or the established-papers runner works.

```bash
R=experiments/discovery_loop/results/guo
TABLES="$R/tables"
LOG=experiments/discovery_loop/logs/guo
.venv/bin/python -m experiments.discovery_loop.tables --json "$SEARCH" --out "$TABLES"
.venv/bin/python -m experiments.discovery_loop select --tables "$TABLES" --out "$R/shapes"
```

`selection.json` lists the formula templates and their zero-based indices.
When present, it limits augmentation and reporting to matching templates.
`shapes.json` in the tables directory maps them to the original submissions.
`select --proved PREVIOUS/shapes` can reuse matching proof records at the same
index. The index alone does not identify a formula.

## Set up Lean

Install Elan and use the pinned toolchain in [lean/](../../lean/README.md).
From the repository root, run the following once.

```bash
(
  cd lean
  lake exe cache get $(awk '/^import Mathlib\./ {print $2}' IdTheory/*.lean | sort -u)
  lake build IdTheory IdTheory.Formula IdTheory.SetNecessity IdTheory.SetJointPart IdTheory.SetMove IdTheory.SetPart IdTheory.SetCancelTwo
)
.venv/bin/python -m discovery.loop.lean lean/calibration/backdoor.json \
  lean/calibration/backdoor_sufficient.lean lean/.lake/calibration
```

The last command checks a supplied proof offline. For extra Mathlib imports,
use `lake exe cache get MODULE` inside `lean/` or fetch the full cache.

The checker accepts only a proof of the generated statement with allowed
axioms. The theory uses positive
finite distributions and assumes the do-calculus rules for sufficiency.
For joint targets the Python translation uses the probability chain rule to
write single-output kernels before Lean checks the statement.

## Discover and prove a criterion

These commands **call Codex**. Choose an index from `selection.json`.
The archived proofs are available to the model, so this setup allows reuse.
Do not count a replay of an archived theorem as an independent discovery.
Keep logs outside `results/` because the model is barred from reading results.

```bash
i=0
.venv/bin/python -m experiments.discovery_loop conjecture --shape "$i" \
  --tables "$TABLES" --out "$R/shapes" --log "$LOG/$i/conjecture"
```

Inspect `conjecture_00.json`. An `exact` criterion agrees with the table and
passes the additional graph checks. Lean can then check both directions
for arbitrary graphs under the theory's assumptions.

```bash
for direction in sufficient necessary; do
  .venv/bin/python -m experiments.discovery_loop prove \
    --conjecture "$R/shapes/conjecture_$(printf '%02d' "$i").json" \
    --direction "$direction" --out "$R/shapes" --log "$LOG/$i/$direction"
done
```

## Use the results offline

```bash
.venv/bin/python -m experiments.discovery_loop augment --out "$R/shapes" --library "$R/library"
.venv/bin/python -m experiments.discovery_loop.report --iteration "guo=$R" --out "$R"
```

Use a fresh library directory when the set of proofs changes.
The library requires an exact criterion, both `proved` records and the two
unchanged Lean files. The report is in `report.md` and `loop.json`. To include the new
procedures in distance comparisons, set `"library": "DIR"` in the experiment
JSON or set `PipelineInput.library`. This adds the procedures in `DIR` and
the bundled set procedures. Only load trusted files. Loading the records
does not recompile the proofs.

For sets of variables, supply a separate `exact_NN.json` with the set criterion,
including `drops` and its rendered conditions. Run `prove` for both directions in
a separate directory, then extend the scalar library.

```bash
.venv/bin/python -m experiments.discovery_loop augment-sets \
  --out SET_SHAPES --base "$R/library" --library "$R/sets"
```

Deriving set conditions from a scalar criterion is still a separate research step.
