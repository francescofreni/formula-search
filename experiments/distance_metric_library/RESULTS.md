# Results (2026-11-30 run)

Every run used `target_bound = 1e-14`, ε = 0.05 and δ = 0.01. Total time was 36 min on one
laptop CPU. The raw output is in `results/`, which git does not track.

## Tier A: correctness against exact ground truth

**Oracles.** HiProF and the independent discrete check (latent parents, 5 random binary
networks) agree on all 256 × 4 = 1,024 validity cells. Neither table has a single
violation of monotonicity, whether checked cell by cell or over all 40,320 chains.

**Exact distances.**

| Pair | Chain distance d | Graph Jaccard |
|---|---:|---:|
| G vs AD{W} | 0.378 | 0.925 |
| G vs FD{M} | 0.095 | 0.625 |
| G vs ID{M,W} | 0.378 | 0.925 |
| AD{W} vs FD{M} | 0.473 | 0.933 |
| AD{W} vs ID{M,W} | 0.000 | 0.000 |
| FD{M} vs ID{M,W} | 0.473 | 0.933 |

- `AD{W}` and `ID{M,W}` are at distance 0. That is correct: `Σ_m P(m|t,w)P(y|t,w,m) = P(y|t,w)`
  for every law, so they are the same functional written two ways.
- The chain distance and the graph-level Jaccard distance are **different quantities**, and
  they are far apart. The paper's text ("what proportion of graphs they disagree on")
  describes the second one, but the estimator targets the first.

**A1 coverage** (100 seeds, 1,060 chains):

- Every pair, and the whole family, landed within ε in **100%** of runs.
- Bias was ≤ 0.001.
- The standard deviation was ≤ 0.008 and the largest error was 0.021.
- Each run averaged 12.7k verifier calls against a worst-case budget of 17.0k, in 4.1 s.

**A2 error as N grows** (50 seeds):

| ε | N | Worst RMSE | RMSE·√N |
|---:|---:|---:|---:|
| 0.1 | 265 | 0.0171 | 0.28 |
| 0.05 | 1,060 | 0.0081 | 0.26 |
| 0.025 | 4,239 | 0.0045 | 0.29 |

The error falls like 1/√N. In practice it is about 6× below ε, because Hoeffding uses the
range [0, 1], while the per-chain scores here have a standard deviation of about 0.27.
A bound based on the variance, such as empirical Bernstein, could cut N by about 10×.

## Tier B: the 19×19 matrix

- **B1 cost.** 2,088 chains per estimate, ~180k HiProF calls, ~108 s per seed. Across the 5
  seeds, the largest per-pair standard deviation is 0.0096.
- **B2 check.** Rescanning 200 chains at every position (95k calls) gave **0** boundary
  mismatches and **0** non-monotone chains.
- **B3 hypotheses** (`b3/b3.json`, `b3/heatmap.svg`, `b3/matrix.csv`):

| | Hypothesis | Result |
|---|---|---|
| H0 | Pairs that are the same functional have d < ε | PASS. `AD{W}`/`ID{M,W}` and `ID{W,Z}`/`ID{M,W,Z}` are both at 0.000 |
| H1 | Every matrix satisfies the triangle inequality | PASS |
| H2 | Adjustment sets are closer to each other than to front-door sets | **FAIL**. Within adjustment: 0.19–0.47. Adjustment vs front-door: 0.30–0.60 |
| H3 | Adjustment vs front-door is above the mean distance | PASS |
| H4 | Each nested ID formula is ≥ ε from its joint-adjustment twin | PASS: 0.11, 0.11, 0.29 |
| H5 | The g-formula has the shortest mean valid prefix | **FAIL by a hair**. G has 1.560 and `ID{C,M}#2` has 1.550, a tie in practice |
| H6 | d correlates positively with factor-set Jaccard | PASS, Spearman ρ = 0.50 |

### What H2 shows

Within a chain, the score depends only on *how far* each formula survives:
`|b₁ − b₂| / max(b₁, b₂)`. It does not depend on *which* added edge breaks each formula.
Adjustment sets of different sizes have very different survival lengths. `AD{W}` has a mean
prefix of 2.18, while `AD{C,W,Z}` has 4.96, because extra covariates block more of the
newly added back-door paths. So the adjustment family spreads out.

The upshot: the chain distance measures **difference in robustness to added edges**. It does
not measure difference in the assumptions a formula relies on. Two formulas broken by
disjoint edges at the same position score 0 on that chain. Whether that is the intended
notion of novelty is a question for the paper. One alternative would compare the *set of
edges* that break each formula. That would need more than a boundary per chain.
