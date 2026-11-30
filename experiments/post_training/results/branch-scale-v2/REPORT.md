# Cold-start branch RL and proof length

Both RL policies started from Qwen2.5-0.5B-Instruct. Each trained for 960 attempts across 40 graphs, in six passes of four attempts per graph. The frozen model and each trained model got 20 attempts on each of the same 12 unseen graphs. There was no supervised warmup. Both training and evaluation awarded distance to the nearest previously known formula on that graph, with zero reward for repeats and dead ends.

## Held-out performance

| Policy | Mean total novelty per graph | Mean farthest distance from ID | Graphs earning reward | Valid completions | Rewarded proposals |
|---|---:|---:|---:|---:|---:|
| Frozen | 0.544 | 0.363 | 11/12 | 189/240 | 26 |
| RL, seed 11 | 0.447 | 0.314 | 10/12 | 191/240 | 26 |
| RL, seed 29 | 0.507 | 0.348 | 11/12 | 186/240 | 27 |

Averaging the two RL runs before pairing by graph, the change in mean total novelty was -0.067. A descriptive 95% graph-bootstrap interval was [-0.190, +0.037]. This interval resamples the 12 selected graph tasks and holds the two training seeds fixed. The matched frozen reference was identical for the two runs.

## Training

| Seed | Rewarded attempts out of 960 | Nonzero updates out of 240 | Graphs earning reward out of 40 |
|---|---:|---:|---:|
| 11 | 55 | 46 | 28 |
| 29 | 57 | 47 | 31 |

In the first 160 training attempts each seed completed 14 three-rule proofs. In the final 160 attempts the counts were 23 and 30, respectively. The first and last passes visited the same graphs. The archive grew across passes, so these figures jointly reflect learning, exploration and changing archive contents.

![Held-out performance and discovery rate by decision count](comparison.png)

## Reachability and search behavior

The audit exhaustively enumerated the menu paths under the three-rule budget. It grouped observationally equivalent formulas separately within each graph and cross-checked the class counts and shortest costs against the DP engine. To compare formulas on a stable scale, the audit used distance to the graph’s ID formula. “Distant” below means estimated distance at least 0.10. The knowledge archive continues to grow during the actual experiment.

| Minimum probability-rule cost | Available alternatives | Distant | Mean distance | Found distant, frozen | Found distant, RL 11 | Found distant, RL 29 | Expected distant, uniform |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | 8 | 8 | 0.312 | 7 | 7 | 7 | 7.9 |
| 1 | 4 | 4 | 0.241 | 2 | 4 | 4 | 2.7 |
| 2 | 315 | 290 | 0.420 | 9 | 11 | 11 | 21.9 |
| 3 | 396 | 393 | 0.399 | 12 | 13 | 12 | 22.4 |

| Minimum non-forced choices | Available alternatives | Distant | Mean distance | Found distant, frozen | Found distant, RL 11 | Found distant, RL 29 | Expected distant, uniform |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 14 | 13 | 0.341 | 9 | 9 | 9 | 11.7 |
| 2 | 199 | 186 | 0.354 | 20 | 24 | 23 | 36.8 |
| 3 | 510 | 496 | 0.429 | 1 | 2 | 2 | 6.5 |

Each discovery count includes a graph/formula class at most once per arm. The uniform reference chooses uniformly among the legal moves at every menu. Its column is the expected number of distinct distant classes reached in 20 attempts per graph, computed from the entire search tree. This reference accounts for branching and forced moves. The numeric indices used by the LLM, menu contents and intermediate subqueries can also affect its choices.

Among the 9 graphs with both two- and three-rule alternatives, the graph-averaged difference in mean distance (three rules minus two) was -0.013. In the bounded search, 9 of the 12 graphs already attained their highest estimated distance within two rules. On 2 graphs, adding a third rule raised the best distance by over 0.05.

DP can produce a multi-rule subproof in one menu choice. Base observations and do-calculus transports cost zero probability rules. A forced selection adds one displayed turn and zero learned decisions. The reward is undiscounted and gives equal credit to each sampled choice in a rewarded trajectory. Longer paths can still be hard to sample because several choices must align. The comparison is observational with respect to proof length.

## Deeper search on a subset

The three held-out graphs with the smallest initial menus at cost five were audited up to five rules. Menu size determined the selection. The policies trained and tested with a cost limit of three.

| Graph | Best through 2 rules | Through 3 | Through 4 | Through 5 |
|---|---:|---:|---:|---:|
| A -> Y; B -> Y; T -> B; A <-> T | 0.060 | 0.060 | 0.292 | 0.292 |
| B -> A; B -> T; B -> Y; T -> Y | 0.300 | 0.300 | 0.476 | 0.476 |
| B -> A; B -> Y; T -> A; T -> Y; A <-> Y | 0.303 | 0.303 | 0.303 | 0.303 |

## Scope and reproduction

The dataset consists of connected, identifiable, four-observed-variable graphs with a directed treatment-to-outcome path. Mixed graphs can have bidirected edges. The generator excluded role-preserving isomorphisms, limited the initial menu to 4,400 characters, and required a candidate that differed from ID on a single-edge extension under HiProF. Selection used no policy outcomes. The results describe this enriched graph family. A first frozen pass revealed automatic prompt truncation at 4,096 tokens. All reported runs restarted with a 32,768-token context and a strict guard. The deepest additional analysis used the same distance draws, the full bounded DP engine, and the first three test graphs after sorting by the cost-five root menu size.

Training distance estimates used 67 random chains and test estimates used 1,060 with a separate seed. The sampling-error bound applies per comparison under the verifier assumptions. Rankings across hundreds of class comparisons have additional uncertainty. The two largest test graphs by number of available formulas dominate pooled class counts. More graphs, training seeds, and longer uncompressed agent decisions would be needed for a general depth-bias claim.

The dataset, resolved settings, raw rollout logs, per-class length catalog and machine-readable summary accompany this file. The optional deeper probe used the archived deeper.py script with experiments/post_training on PYTHONPATH and the bundle as its working directory. Rerun instructions are in the experiment README. Both trained LoRA adapters are on the pod under /workspace/formula-runs/branch-scale-v2.
