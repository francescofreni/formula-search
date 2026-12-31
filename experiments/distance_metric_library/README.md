# Distance evaluation on library formulas

This directory evaluates the chain distance in `src/distance_metric` on identifying
formulas from the identification library in `library/` (package `id_formulas`). It asks
two questions:
1. **Is the estimate correct?** Does `d̂` match the exact chain distance within the
   Hoeffding guarantee, and does validity really decrease along chains, which binary
   search assumes?
2. **Is it useful?** Does the matrix of distances between library formulas reflect what
   we know about the procedures that produced them?

Use the [repository installation](../../README.md#installation). This
historical comparison fixes the first five procedures (g-formula, back-door,
complete adjustment, front-door and ID) and explicitly allows bidirected
edges in its graph extensions. The pipeline defaults are unchanged.

## Reference graphs

| Tier | DAG | Formulas | Optional edges |
|---|---|---|---|
| A (exact) | `W→T, W→Y, T→M→Y` | 4: `G`, `AD{W}`, `FD{M}`, `ID{M,W}` | Fixed family of 8 (`W→M`, `T→Y`, six bidirected), so 256 subgraphs and 8! chains |
| B (realistic) | `W→T, W→Y, Z→T, T→M→Y, C→Y` | 19 | Automatic: a random topological order per chain, all missing forward and bidirected edges (24 per chain) |

Labels: `G` is the g-formula, `AD{S}` is adjustment for `S`, `FD{S}` is front-door through `S`, and
`ID{S}` is ID on the latent projection onto `{T, Y} ∪ S`. A suffix `#k` separates
formulas from different topological orders.

## Files

| File | Content |
|---|---|
| `convert.py` | Library `Expr` → hiprof string. Products are reordered to be sequential, and no simplification is applied |
| `reference.py` | The two reference graphs, their formulas and labels |
| `oracle.py` | Validity tables over all subgraphs: HiProF, and an independent discrete check that turns bidirected edges into latent parents and compares with `P(y \| do(t))` in random binary networks |
| `exact.py` | Exact chain distance (binary-search and linear-scan versions), graph-level Jaccard distance, and a monotonicity count |
| `analysis.py` | Matrix helpers, functional-equality check, Spearman correlation, clustering, SVG heatmap |
| `run.py` | Experiments (below) |

## Experiments

```bash
python -m experiments.distance_metric_library exact   # Tier A validity tables and exact distances
python -m experiments.distance_metric_library a1      # coverage over 100 seeds, epsilon = 0.05
python -m experiments.distance_metric_library a2      # error at epsilon = 0.1, 0.05, 0.025 (50 seeds)
python -m experiments.distance_metric_library b1      # Tier B 19x19 matrix, 5 seeds
python -m experiments.distance_metric_library b2      # linear-scan check of 200 recorded chains
python -m experiments.distance_metric_library b3      # hypotheses, heatmap, CSV
```

Results are written to `results/<experiment>/`, which is not tracked by git. The Tier B
estimates use `delta / 171` for each pair, which is a union bound over the 171 pairs.
With epsilon 0.05, that gives 2,088 chains per estimate.
