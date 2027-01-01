"""Verify chronology, guards, scores and locked formula inputs in the focused manuscripts."""
from pathlib import Path
import sys,json,io,contextlib,math
import numpy as np
import variance,rotation,affine,gramclock,reorder,buffer
import labelorder,word,even,relay,spin,reflection_report,relay_report,label_checks
from ledger import verify,trial,sha

def same(a,b,where):
    if isinstance(a,dict):
        assert a.keys()==b.keys(),(where,a.keys()^b.keys())
        for k in a:same(a[k],b[k],where+'/'+k)
    elif isinstance(a,list):
        assert len(a)==len(b),where
        if a and isinstance(a[0],(float,int)) and None not in a:np.testing.assert_allclose(a,b,atol=2.e-8,rtol=2.e-8,err_msg=where)
        else:
            for i,(q,r) in enumerate(zip(a,b)):same(q,r,where+'/'+str(i))
    elif isinstance(a,(float,np.floating)):np.testing.assert_allclose(a,b,atol=2.e-8,rtol=2.e-8,err_msg=where)
    else:assert a==b,where
def risk_and_pairs(r,p,raw):
    scores=np.loadtxt(r/'outcomes.csv',delimiter=',',skiprows=1)
    models=np.load(r/'models.npz');total=0
    for i,c in enumerate(p['cells']):
        d=c['d'];n=c['reps']
        with np.load(r/f'cell_{i}.npz') as a:
            z=a['curve'];w=a['weights']
            assert np.count_nonzero(z[...,0])==0,(r,i,'numerical guard, check first failure')
            np.testing.assert_array_equal(w,models[str(i)])
            if raw:
                assert not np.ptp(a['meta'][:,2:].reshape(n,3,3),axis=1).any()
                w=w.reshape(n,3,-1)
        s=scores[scores[:,0]==i].reshape(n,w.shape[1],-1)
        seed=p['validation'] if raw else p['valid']
        for j,wt in enumerate(w):
            x=np.random.default_rng([seed,i,j]).standard_normal((p['tests']*2,d))
            for l,v in enumerate(wt):
                if raw:
                    direction=v[2:2+d]-v[d+2:]
                    risk=variance.excess(v,d,p['shape'],88)
                    np.testing.assert_allclose(s[j,l,15],risk,atol=4.e-8,rtol=2.e-7)
                    np.testing.assert_allclose(direction[0]/np.linalg.norm(direction),s[j,l,8],atol=3.e-11)
                    assert affine.pairedrow(x,direction)==s[j,l,14]
                else:
                    u=v[2:2+d];row=v[2+d:];pvec=v[0]*u+v[1]*row
                    np.testing.assert_allclose(1.+(v[0]-1.)**2+pvec@pvec,s[j,l,11],atol=2.e-11)
                    assert affine.pairedrow(x,row)==s[j,l,14] and affine.pairedrow(x,pvec)==s[j,l,15]
                total+=1
    return total
def others(r,p,mod):
    if mod is gramclock:
        for i,c in enumerate(p['cells']):
            z,h,_=gramclock.readall(r,p,i)
            assert z[:,0].sum()==0 and np.abs(h[:,:,0]).sum()==0
            assert np.isfinite(h).all() and np.isfinite(z).all()
            np.testing.assert_array_equal(c['initial'],gramclock.prior(c['d'],c['reps'],p['rho'],c['init']))
            for k,start,n,L in gramclock.jobs(p):
                if k!=i:continue
                with np.load(r/gramclock.filename(k,start)) as f:
                    g=f['curve']
                    assert np.count_nonzero(g[...,0])==0
                    assert np.max(abs(g[...,6]))<=1+1.e-12 and np.min(g[...,7])>0
        return 'all reduced trajectories'
    n=0
    for i,c in enumerate(p['cells']):
        if mod is reorder:H,*_=mod.loadcell(r,p,i,validate=True)
        else:H,*_=mod.loadcell(p,r,i,revalidate=True)
        assert np.count_nonzero(H[:,:,:,0])==0,(r,i,'recompute all first-failure scores')
        assert np.isfinite(H).all()
        n+=H[:,:,:,0].size
    if mod is buffer:assert n==60288
    return str(n)+' neural checkpoint guards, all zero'
def chronology():
    names=[m.name for m in (variance,rotation,affine,gramclock,reorder,buffer)]
    def times(t):
        r=trial(t);return json.loads((r/'forecast.json').read_text())['utc'],json.loads((r/'receipt.json').read_text())['finished']
    v,ro,a,g,o,b=map(times,names)
    assert v[1]<ro[0] and a[0]<g[0] and g[0]<a[1] and o[0]<b[0]<o[1]
    r=trial(affine.name)
    x=json.loads(Path('notes/affine-recovery.json').read_text())
    assert x['forecast']==sha(r/'forecast.json') and x['cell_0']==sha(r/'cell_0.npz')
    r=trial(reorder.name)
    for f in ('reorder-recovery','reorder-continuity','reorder-final'):
        x=json.loads(Path('notes/'+f+'.json').read_text())
        if f=='reorder-final':
            assert x['receipt']==sha(r/'receipt.json')
            assert all(sha(r/k)==h for k,h in x['source']['previous'].items())
        else:
            assert x['forecast']==sha(r/'forecast.json')
            assert all(sha(r/k)==h for k,h in dict(x['batches']).items())
    print('Local chronology and recovery joins verified',flush=True)
def extra(mod,quick):
    r=trial(mod.name);p=verify(mod.name,True)
    score={even:reflection_report.score,relay:relay_report.score}.get(mod,mod.score)()
    assert score.get('stops',0)==0
    if mod is relay:
        note=json.loads(Path('notes/relay-recovery.json').read_text())
        assert note['forecast']==sha(r/'forecast.json')
        assert len(note['retained'])==17 and all(sha(r/k)==h for k,h in note['retained'].items())
    if mod is labelorder:assert label_checks.valid_grid(p)
    for i,c in enumerate(p['cells']):
        if mod is word:
            z,_,_=mod.read(p,r,i)
            assert not np.any(z[...,0])
            for j,k,n in mod.chunks(p):
                if i!=j:continue
                with np.load(r/mod.fname(j,k)) as x:
                    a=x['full'];s=x['summaries'][:len(a)]
                    if len(a):
                        np.testing.assert_allclose(a[...,0]*s[...,2],s[...,4],atol=2.e-12)
                        np.testing.assert_allclose(np.sum(a[...,1:]**2,axis=-1),s[...,3],atol=2.e-12)
        elif mod is labelorder:
            z,*_=mod.loadcell(p,r,i,True)
            assert not np.any(z[...,0])
        else:
            x=mod.loadcell(p,r,i,True)
            if mod is spin:
                assert np.all(np.diff(np.where(x['hit']<0,c['T']+1,x['hit']),axis=-1)>=0)
            else:assert not np.any(x['bad'])
    print(mod.name,'all stored sets, controls and guards verified',flush=True)
    if not quick:
        with contextlib.redirect_stdout(io.StringIO()):rebuilt=mod.plan()
        same(p,rebuilt,mod.name)
        print(mod.name,'locked forecast regenerated',flush=True)
def run(quick=False):
    chronology()
    for m in (variance,rotation,affine,gramclock,reorder,buffer):
        n=m.name;r=trial(n);p=verify(n,True)
        q=m.score();assert q['stops']==0,n
        result=risk_and_pairs(r,p,m in (variance,rotation)) if m in (variance,rotation,affine) else others(r,p,m)
        print(n,'observations verified',result,flush=True)
        if not quick:
            with contextlib.redirect_stdout(io.StringIO()):rebuilt=m.plan()
            same(p,rebuilt,n)
            print(n,'all locked forecast values regenerated',flush=True)
    for m in (labelorder,word,even,relay,spin):extra(m,quick)
    import choice
    choice.audit(rebuild=not quick)
    if not quick:
        with contextlib.redirect_stdout(io.StringIO()):rebuilt=choice.plan()
        same(verify(choice.name,True),rebuilt,choice.name)
        print('51-choice locked forecast regenerated',flush=True)
    print('Focused checks passed',flush=True)
if __name__=='__main__':run('--quick' in sys.argv)
