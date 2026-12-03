# One-step formula discovery

With your OpenAI API key configured, run this example from the repository root.

```bash
.venv/bin/python -m formula_search.agentic.one_step \
  --graph 'X -> Y; Z -> Y' \
  --query 'p(Y | do(X))' \
  --prompt validity-domain
```

The JSON output includes the proposals, HiProF verdicts, ID baseline, and mean
pairwise distances for the accepted proposals alone and with the baseline.
