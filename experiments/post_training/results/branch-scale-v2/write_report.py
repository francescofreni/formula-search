import json
from pathlib import Path
from collections import Counter,defaultdict
from statistics import fmean
from branch_summary import summarize, jsonl
out=Path('.');d=summarize(out)
def j(path,obj): path.write_text(json.dumps(obj,indent=2)+'\n')
catalog=jsonl(out/'lengths.jsonl')
envelope={}
for dim in ('min_cost','min_decisions'):
 vals=[[max((c['distance'] for c in g['classes'].values() if c[dim]<=b),default=0.) for b in range(4)] for g in catalog]
 envelope[dim]=dict(mean_best_by_budget=list(map(fmean,zip(*vals))),
                    first_best=dict(Counter(v.index(max(v)) for v in vals)),
                    gains_over_point05=sum(v[3]-v[2]>.05 for v in vals))
d['envelope']=envelope
u=[]
for g in catalog:
 m=defaultdict(float)
 for c in g['classes'].values(): m[c['distance']]+=c['mass']
 m[0]+=g['uniform_dead_end']
 last=cdf=ex=0
 for val,p in sorted(m.items()):
  ex+=(val-last)*(1-cdf**20)
  cdf+=p;last=val
 u.append(ex)
d['uniform_expected_mean_best']=fmean(u)
extra=jsonl(out/'deeper.jsonl')
d['deeper_probe']=[dict(graph=g['graph'],classes=len(g['scores']),
        best=[max((v['distance'] for v in g['scores'] if v['cost']<=b), default=0) for b in (2,3,4,5)]) for g in extra]
j(out/'summary.json',d)
L=['# Cold-start branch RL and proof length','', 'Both RL policies started from Qwen2.5-0.5B-Instruct. Each trained for 960 attempts across 40 graphs, in six passes of four attempts per graph. The frozen model and each trained model got 20 attempts on each of the same 12 unseen graphs. There was no supervised warmup. Both training and evaluation awarded distance to the nearest previously known formula on that graph, with zero reward for repeats and dead ends.','', '## Held-out performance','','| Policy | Mean total novelty per graph | Mean farthest distance from ID | Graphs earning reward | Valid completions | Rewarded proposals |','|---|---:|---:|---:|---:|---:|']
for a,p in d['performance'].items():
 label='Frozen' if a=='frozen' else f'RL, seed {a}'
 L.append(f"| {label} | {p['mean_total_novelty']:.3f} | {p['mean_best_distance']:.3f} | {p['graphs_positive']}/12 | {p['valid']}/240 | {p['positive']} |")
m,lo,hi=d['paired_mean_delta_bootstrap']
L+=['',f'Averaging the two RL runs before pairing by graph, the change in mean total novelty was {m:+.3f}. A descriptive 95% graph-bootstrap interval was [{lo:+.3f}, {hi:+.3f}]. This interval resamples the 12 selected graph tasks and holds the two training seeds fixed. The matched frozen reference was identical for the two runs.', '', '## Training','','| Seed | Rewarded attempts out of 960 | Nonzero updates out of 240 | Graphs earning reward out of 40 |','|---|---:|---:|---:|']
for s,p in d['training'].items():
 L.append(f"| {s} | {p['discoveries_rewarded']} | {p['updates']} | {p['graphs_rewarded']} |")
L+=['','In the first 160 training attempts each seed completed 14 three-rule proofs. In the final 160 attempts the counts were 23 and 30, respectively. The first and last passes visited the same graphs. The archive grew across passes, so these figures jointly reflect learning, exploration and changing archive contents.']
L+=['', '![Held-out performance and discovery rate by decision count](comparison.png)']
L+=['','## Reachability and search behavior','','The audit exhaustively enumerated the menu paths under the three-rule budget. It grouped observationally equivalent formulas separately within each graph and cross-checked the class counts and shortest costs against the DP engine. To compare formulas on a stable scale, the audit used distance to the graph’s ID formula. “Distant” below means estimated distance at least 0.10. The knowledge archive continues to grow during the actual experiment.', '']
for dim,label in [('min_cost','Minimum probability-rule cost'),('min_decisions','Minimum non-forced choices')]:
 L+=[f'| {label} | Available alternatives | Distant | Mean distance | Found distant, frozen | Found distant, RL 11 | Found distant, RL 29 | Expected distant, uniform |','|---|---:|---:|---:|---:|---:|---:|---:|']
 for k,x in sorted(d['depth'][dim].items()):
  h=x['found_far']
  L.append(f"| {k} | {x['classes']} | {x['far']} | {x['mean_distance']:.3f} | {h['frozen']} | {h['11']} | {h['29']} | {x['expected_uniform_far']:.1f} |")
 L.append('')
L += ['Each discovery count includes a graph/formula class at most once per arm. The uniform reference chooses uniformly among the legal moves at every menu. Its column is the expected number of distinct distant classes reached in 20 attempts per graph, computed from the entire search tree. This reference accounts for branching and forced moves. The numeric indices used by the LLM, menu contents and intermediate subqueries can also affect its choices.','']
cm=d['graphwise_distance_three_minus_two']['min_cost']
L += [f"Among the {cm['graphs']} graphs with both two- and three-rule alternatives, the graph-averaged difference in mean distance (three rules minus two) was {cm['mean']:+.3f}. In the bounded search, {sum(v for k,v in envelope['min_cost']['first_best'].items() if k<=2)} of the 12 graphs already attained their highest estimated distance within two rules. On {envelope['min_cost']['gains_over_point05']} graphs, adding a third rule raised the best distance by over 0.05.",'',
'DP can produce a multi-rule subproof in one menu choice. Base observations and do-calculus transports cost zero probability rules. A forced selection adds one displayed turn and zero learned decisions. The reward is undiscounted and gives equal credit to each sampled choice in a rewarded trajectory. Longer paths can still be hard to sample because several choices must align. The comparison is observational with respect to proof length.', '', '## Deeper search on a subset','','The three held-out graphs with the smallest initial menus at cost five were audited up to five rules. Menu size determined the selection. The policies trained and tested with a cost limit of three.', '', '| Graph | Best through 2 rules | Through 3 | Through 4 | Through 5 |','|---|---:|---:|---:|---:|']
for r in d['deeper_probe']: L.append('| '+r['graph']+' | '+' | '.join(f'{v:.3f}' for v in r['best'])+' |')
L += ['','## Scope and reproduction','','The dataset consists of connected, identifiable, four-observed-variable graphs with a directed treatment-to-outcome path. Mixed graphs can have bidirected edges. The generator excluded role-preserving isomorphisms, limited the initial menu to 4,400 characters, and required a candidate that differed from ID on a single-edge extension under HiProF. Selection used no policy outcomes. The results describe this enriched graph family. A first frozen pass revealed automatic prompt truncation at 4,096 tokens. All reported runs restarted with a 32,768-token context and a strict guard. The deepest additional analysis used the same distance draws, the full bounded DP engine, and the first three test graphs after sorting by the cost-five root menu size.', '',
'Training distance estimates used 67 random chains and test estimates used 1,060 with a separate seed. The sampling-error bound applies per comparison under the verifier assumptions. Rankings across hundreds of class comparisons have additional uncertainty. The two largest test graphs by number of available formulas dominate pooled class counts. More graphs, training seeds, and longer uncompressed agent decisions would be needed for a general depth-bias claim.', '',
'The dataset, resolved settings, raw rollout logs, per-class length catalog and machine-readable summary accompany this file. The optional deeper probe used the archived deeper.py script with experiments/post_training on PYTHONPATH and the bundle as its working directory. Rerun instructions are in the experiment README. Both trained LoRA adapters are on the pod under /workspace/formula-runs/branch-scale-v2.']
(out/'REPORT.md').write_text('\n'.join(L)+'\n')
