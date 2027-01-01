"""A time-indexed comparator for trial 49, with the original plan and score left intact."""
import json,math
import numpy as np
from scipy.special import ndtr
import relay
from ledger import verify,trial

def comparator(c,p):
    k=c['forecast'][0][1]
    x=np.arange(1,c['T']//c['d']+1)
    level=.5*math.log(c['d'])+k['J']-math.log(p['sd'])-p['efficiency']*x
    q=2.*ndtr(-np.exp(level))
    for a in c['forecast']:
        np.testing.assert_allclose(q[-1],a[1]['zero'],atol=3.e-14)
        np.testing.assert_allclose(2.*ndtr(-np.exp(level)/a[1]['P']),a[1]['trajectory'],atol=3.e-14)
    return q

def score():
    y=relay.score()
    assert y['stops']==0
    r=trial(relay.name);p=verify(relay.name,True)
    rng=np.random.default_rng(p['resample'])
    groups={True:[],False:[]}
    for j,(c,out) in enumerate(zip(p['cells'],y['cells'])):
        z=relay.loadcell(p,r,j);n=c['reps'];d=c['d'];q=comparator(c,p)
        g=np.arange(1,len(q)+1)*d
        idx=np.vstack([np.arange(n),rng.integers(0,n,(4000,n))])
        fields=[]
        for k,arm in enumerate([0,4]):
            hits=z['hit'][:,arm,1,None]
            obs=(hits>=0)&(hits<=g)
            f=c['forecast'][k][1]
            main=np.mean((obs-f['trajectory'])**2,axis=1)
            old=np.mean((obs-f['zero'])**2,axis=1)
            np.testing.assert_allclose([main.mean(),old.mean()],out['metrics']['estimate'][20+5*k:22+5*k],atol=2.e-14)
            new=np.mean((obs-q)**2,axis=1)
            fields.extend([new,main-new])
        values=np.column_stack(fields)[idx].mean(axis=1)
        out['comparator']=relay.iq(values);groups[c['raw']].append(values)
    for raw,name in [(True,'full'),(False,'reduced')]:
        y[name]['comparator']=relay.iq(np.mean(groups[raw],axis=0))
    y['comparator_names']=['time_omit_order','delta_order','time_omit_small','delta_small']
    y['comparator_note']='The frozen zero field holds only the last value of the omitted-projection CDF. Original metrics keep the broadcast of that scalar at every time. The additional comparator recomputes the full time course from the same frozen parameters. The comparison was corrected after observing the results.'
    return y
if __name__=='__main__':print(json.dumps(score(),indent=2))
