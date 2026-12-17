# Best-first formula discovery

With `OPENAI_API_KEY` configured, run this example from the repository root.

```bash
.venv/bin/python -m formula_search.agentic.best_first \
  --graph 'X -> Y; Z -> Y' \
  --query 'p(Y | do(X))' \
  --max-steps 12 \
  --option-seed 42
```

The agent has 12 moves across all open branches. Each move expands a partial
formula or submits a completed formula to HiProF. The agent sees the remaining
budget and the formulas already accepted. The optional `--option-seed`
reproduces the order of the shuffled choices along the same search path.

The JSON report includes each proposal, its derivation, and its HiProF verdict.
`mean_pairwise_distance` scores the accepted formulas together.
`mean_pairwise_distance_with_baseline` also includes the ID algorithm's formula.
`farthest_from_baseline` gives the most distant accepted formula and its
distance, or `null` if none were accepted.

For a single treatment and outcome without conditioning, `library_distances`
also compares each accepted formula to every entry in `library_formulas`.
See [Agent comparisons](../../../../README.md#agent-comparisons) for the fields.
