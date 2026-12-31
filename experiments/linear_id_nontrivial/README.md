# Reproducing the paper experiments

These are Yahang Qi's offline experiments from `yahang/exact-set-formulas`
(`433a1de`). For a single graph and query, use the
[JSON pipeline](../established_papers/README.md). Run the commands below
from the repository root. They use no language model.

## Reconstruct the libraries

```bash
R=experiments/linear_id_nontrivial/results/paper
P=experiments.linear_id_nontrivial
.venv/bin/python -m "$P.prepare" --out "$R/library"
```

Use a fresh output directory. `prepare` reads [the proofs](../../lean/Proofs/),
checks their checksum and paired statements, and exports scalar libraries of 13, 32 and 66
procedures plus the 66 `exact_NN.json` set conditions. The scalar folders
reproduce successive stages of the paper. Proof status comes from the archive.
Run `lake build Proofs` in `lean/` for a fresh Lean check.

## Compare across four-node graphs

The full sweep is expensive. For a smoke test, add `--last 2` to **both**
`exhaustive` commands and use a separate results directory. A partial sweep
only describes the graphs it includes.

```bash
.venv/bin/python -m "$P" exhaustive --grammar g0 g1 g2 --shard 0 --shards 1 --out "$R/lonly"
.venv/bin/python -m "$P" exhaustive --grammar g0 g1 g2 --shard 0 --shards 1 --out "$R/lplus" --library "$R/library/scalar13"
.venv/bin/python -m "$P.main_test" --run "$R/lplus" --library "$R/library/scalar13" --out "$R/selection"
.venv/bin/python -m "$P.filtered_gap" --run "$R" --library "$R/library/scalar13" --library-new "$R/library/scalar66" --out "$R/gap"
```

- `exhaustive` enumerates products, treatment copies and normalized ratios
  on labeled ADMGs where the treatment reaches the outcome and ID succeeds.
  The first run uses the original nine procedures. The second adds only
  the selected 13. `--shard i --shards n` partitions a run across workers.
- `main_test` retains a candidate if no single library formula is returned
  on every tested graph where the candidate works. It groups equivalent
  library formulas using numerical fingerprints. A procedure can fail to
  return a formula even on a graph where that formula is valid.
- `filtered_gap` reports how many formula classes remain after each library
  expansion. It also reports the subset where conditioning on treatment
  alone fails. Use `scalar32` for the intermediate comparison.

To test actual validity against individual library formulas, use the
`candidates`, `shapes`, `table` and `separate` stages described in
[the experiment runner](./__main__.py). `separate` records a counterexample
when it finds one and reports unresolved cases separately.

## Check the set conditions

```bash
.venv/bin/python -m "$P.set_check" table --library "$R/library/scalar66" --shapes 19 --sizes 2,1 --graphs admgs --count 10 --out "$R/sets"
.venv/bin/python -m "$P.set_check" check --library "$R/library/scalar66" --shapes 19 --tables "$R/sets" --exact "$R/library/exact"
```

Here role A contains two variables and role B contains one. `set_sparse`
checks sparse graphs by edge count. `set_exhaustive` uses a numerical
screen and supports up to eight nodes including hidden variables.

## Other checks

- `misspecification` and `formula_robustness` take `--run "$R" --library "$R/library/scalar66" --out DIR` after the full sweep.
- `positivity --library "$R/library/scalar66" --out DIR` checks the 19
  published support conditions for shapes 15 through 34, excluding 16.
- [Scaling](../linear_id_scaling/) and [closed-form](../linear_id_closed_form/)
  experiments benchmark the linear systems. The [distance benchmark](../distance_metric_library/README.md)
  compares the sampled and exact chain scores.
- `.venv/bin/python -m figures` renders both paper figures with pdfLaTeX.

After [building Lean](../../lean/README.md#building-and-checking), compare
the values of the 66 formulas in Python and Lean.

```bash
C="$PWD/$R/crosscheck"
.venv/bin/python -m experiments.lean.crosscheck_formula gen "$R/library/scalar66" "$C"
(cd lean && lake env lean "$C/Values.lean") > "$C/lean.log"
.venv/bin/python -m experiments.lean.crosscheck_formula compare "$C" "$C/lean.log"
```

`experiments.lean.crosscheck` checks scalar criteria. For set formulas
and criteria, use `experiments.lean.crosscheck_sets` with `"$R/library/exact"`
and `Sets.lean`.
