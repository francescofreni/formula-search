import json
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
s=json.loads(Path('summary.json').read_text())
fig,(ax,bx)=plt.subplots(1,2,figsize=(10,3.9),constrained_layout=True)
fig.patch.set_facecolor('white')
for a in (ax,bx):
    a.spines[['top','right']].set_visible(False)
    a.tick_params(labelsize=9)
    a.set_axisbelow(True)
    a.grid(axis='y',alpha=.18)
colors=['#246F88','#974723','#705CA3']
rows=s['per_graph']
upper=1.05*max(r[k] for r in rows for k in ('11','29','frozen'))
ax.plot([0,upper],[0,upper],color='#aaa',linestyle='--',lw=1)
for name,color,marker in [('11',colors[1],'o'),('29',colors[2],'+')]:
    ax.scatter([v['frozen'] for v in rows],[v[name] for v in rows],
               color=color,marker=marker,s=39,alpha=.82,label=f'RL seed {name}')
ax.set(xlim=(-.04,upper),ylim=(-.04,upper),xlabel='Frozen model',ylabel='Distance-trained model',
       title='Novelty reward per held-out graph')
ax.legend(frameon=False,fontsize=8)
ax.xaxis.set_major_locator(MaxNLocator(5)); ax.yaxis.set_major_locator(MaxNLocator(5))
bins=s['depth']['min_decisions']
for name,offset,color in [('frozen',-.25,colors[0]),('11',0,colors[1]),('29',.25,colors[2])]:
    y=[100*v['found_far'][name]/v['far'] for v in bins.values()]
    x=[int(i)+offset for i in bins]
    bars=bx.bar(x,y,width=.21,color=color,label='Frozen' if name=='frozen' else f'RL {name}')
    for xj,yj in zip(x,y):
        bx.text(xj,yj+1.2,f'{yj:.1f}' if yj<10 else f'{yj:.0f}',ha='center',fontsize=7)
bx.set(xlabel='Minimum non-forced choices',ylabel='Reachable distant classes found (%)',
       xticks=[1,2,3],ylim=(0,105),title='Discovery in 20 attempts per graph')
bx.legend(frameon=False,fontsize=8,ncol=3,loc='upper right')
for suffix in ('png','pdf'):
    fig.savefig('comparison.'+suffix,dpi=165,bbox_inches='tight')
