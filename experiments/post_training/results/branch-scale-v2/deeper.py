"""Depth-five sensitivity on the three held-out tasks with the smallest root menus."""
import json
import random
from pathlib import Path
from branch_lengths import chain_panel
from distance_metric import DistanceConfig
from formula_search.derivation import derive
from post_training.branch import BranchEnvironment
from post_training.causal import canonical_task
from post_training.demonstrations import _cost
rows=[json.loads(l) for l in Path('ds/test.jsonl').read_text().splitlines()]
def menu_size(r):
    e=BranchEnvironment(); e.reset(**{**r,'max_cost':5}); return e.count
with Path('deeper.jsonl').open('x') as out:
    for r in sorted(rows,key=menu_size)[:3]:
        task=canonical_task(r['graph'],r['treatment'],r['outcome'])
        ref=r['baselines'][0]
        cfg=DistanceConfig(graph=task.graph,target=task.target,formulas=(ref,ref),seed=r['distance_seed'],epsilon=r['epsilon'],delta=r['delta'])
        random.seed(r['distance_seed'])
        panel=chain_panel(cfg)
        proofs=derive(*task,5)
        print('scoring',len(proofs),task.graph,flush=True)
        scores=[dict(cost=_cost(d),distance=panel(d.formula),formula=d.formula) for d in proofs]
        out.write(json.dumps(dict(graph=r['graph'],scores=scores))+'\n');out.flush()
