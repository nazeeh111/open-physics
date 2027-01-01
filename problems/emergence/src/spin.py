"""Prospective external-domain test, local heat-bath updates of three-dimensional spins."""
from pathlib import Path
import numpy as np
import json,math,io,subprocess,sys
import spinlaw as law
from ledger import verify,begin,finish,freeze,sha,trial

name='50-spin'
sources=['src/spin.py','src/spin.cpp','src/spinlaw.py']
def plan():
    p=dict(K=6.,seed=52031607,key=7932701,bootstrap=9507704,levels=[.22,.35,.50],cells=[],
      normal_reps=16384,checkpoints=64,
      design='For a mean-field ferromagnet on S^2 with uniaxial interaction, change the axis globally at specified times. Replace one uniform site per update from the heat bath excluding itself at coupling 6. Initialize independent uniform unit spins. All arms share the entire initial sample and the list of sites, inverse-CDF uniforms and azimuth angles within a set. Use duration quotas T/4 along each of x,y,z and an oblique direction h. Split schedule x,h,y,h,z divides h equally. Single schedule x,h,y,z keeps each axis together. Disconnected replaces h by (1,1,0)/sqrt(2) and uses split order. Short second pulse uses n/8 on the second h, remainder on the first. Weak bridge replaces the last component of h by n^(-1/8), preserving unit length, for both split and single. No trajectory pilot. All design inputs come from the local rule, the growth eigenvalue, the nonlinear time integral and an auxiliary Gaussian calculation.',
      forecasts='Select T for the split schedule at leading probability .75 at .35, rounding to a multiple of eight. First passage of absolute magnetization norm is detected at every single-site update. Leading projection formula for split, its short pulse and weak split variants only. In the short variant correct the projection factor by (1-exp(-1/4)); a pulse of bounded duration cannot be treated as a long block. The formula does not estimate early passage in interrupted schedules. In all six arms, a second surrogate solves the small-amplitude Gaussian process with noise covariance (2/3)I per sweep at sqrt(n) scale. Track the joint law of the growing components at all completed block ends and the current time. Use two independent normal ensembles per forecast and integrate the last innovation analytically. Convert the level through the axial reciprocal-drift integral. This approximation to the full first-passage law can miss interior events and nonlinear effects. Compare with a single-axis growth forecast dropping projection costs. The split-weak budget does not recenter on its own critical window.',
      score='Primary dimensions 16384 and 65536 with equal weights and 4000 within-cell paired bootstrap resamples. Other two sizes are stress tests. Average Brier over 64 equispaced checkpoints to the nearest update, ties to even. Censor times at infinity. Separate incidence, median, terminal exceedance and crossing before the final block. Report every dimension and secondary level. Preserve magnetization at every checkpoint and block end, all crossing times and maximum magnetization, plus norm and final state summation checks. Measure seconds generating the coupled draws and updating all spins. No use of a learned or fitted temperature.',
      hypotheses='On the two primary sizes mean incidence at .35 for split higher by at least .12 than single, .12 than disconnected and .12 than the brief second pulse. Mean absolute error of the six finite-incidence forecasts across those sizes below .14; split leading mean incidence within .14 of .75 and mean relative median timing error below .18. Compare the finite surrogate Brier with omission of projections for all arms, and its Brier with the split leading forecast for that arm. Expect lower Brier than the omission. No superiority condition relative to the split leading forecast. In the weak-bridge stress contrast report the split-minus-single difference without a finite minimum effect. All hits count even if the final arm is below threshold.')
    for j,(n,reps) in enumerate([(256,144),(2048,144),(16384,160),(65536,128)]):
        T=law.budget(n);arms=law.define(n,T)
        pred=[law.forecast(a,n,T,p['levels'],p['key']+100*j+i,p['normal_reps']) for i,a in enumerate(arms)]
        print(n,T,reps,'leading',round(pred[0]['leading'][-1],5),'finite',np.round([a['linear'][1][-1] for a in pred],4),'refinement',max(x['difference'] for x in pred),flush=True)
        p['cells'].append(dict(n=n,T=T,arms=arms,reps=reps,seed=p['seed']+1000*j,forecast=pred))
    return p

def jobs(p):
    for j,c in enumerate(p['cells']):
        for i in range(0,c['reps'],8):yield j,i,min(8,c['reps']-i)
def path(j,i):return f'cell{j}-{i:03d}.npz'
def grid(c):return np.array([round(i*c['T']/64) for i in range(1,65)])
def sample(p,c,i,n):
    args=[1,c['n'],c['T'],6,n,i,c['seed'],p['K']]
    for a in c['arms']:
        args.extend([*np.asarray(a['axes']).ravel(),len(a['blocks']),*np.asarray(a['blocks']).ravel()])
    s=subprocess.run(['work/spin'],text=True,input=' '.join(map(str,args))+'\n',check=True,capture_output=True)
    x=np.loadtxt(io.StringIO(s.stdout),ndmin=2)
    assert x.shape==(n,5+6*(64*3+5*3+6)) and np.isfinite(x).all()
    y=x[:,4:-1].reshape(n,6,-1)
    return dict(seed=c['seed']+i,idx=x[:,0].astype(int),initial=x[:,1:4],seconds=x[:,-1],
           curves=y[:,:,:192].reshape(n,6,64,3),boundary=y[:,:,192:207].reshape(n,6,5,3),hit=y[:,:,207:210].astype(int),
           peak=y[:,:,210],unit_error=y[:,:,211],sum_error=y[:,:,212])
def check(p,c,i,n,z,extra=False):
    np.testing.assert_array_equal(z['idx'],np.arange(i,i+n))
    assert z['seed']==c['seed']+i and z['curves'].shape==(n,6,64,3)
    assert z['hit'].shape==(n,6,3) and (z['hit']>=-1).all() and (z['hit']<=c['T']).all()
    assert np.max(z['unit_error'])<1.e-11 and np.max(z['sum_error'])<1.e-10
    r=np.linalg.norm(z['curves'],axis=-1)
    assert np.all((z['peak']>=r.max(axis=-1)-1.e-12)&(z['peak']<=1.+1.e-10))
    g=grid(c)
    for k,t in enumerate(p['levels']):
        h=z['hit'][:,:,k]
        assert np.all((h>=0)==(z['peak']>=t))
        assert not np.any((r>=t)&(h[:,:,None]>g))
    for j,a in enumerate(c['arms']):
        ends=np.cumsum([t for k,t in a['blocks']])
        for b,u in enumerate(ends):
            if u in g:np.testing.assert_allclose(z['boundary'][:,j,b],z['curves'][:,j,np.nonzero(g==u)[0][0]],atol=1.e-13)

def run(resume=False):
    if resume:
        p=verify(name);r=trial(name)
        assert not (r/'receipt.json').exists() and json.loads((r/'started.json').read_bytes())['forecast']==sha(r/'forecast.json')
    else:r,p=begin(name)
    for j,i,n in jobs(p):
        c=p['cells'][j];f=r/path(j,i)
        if resume and f.exists():
            with np.load(f) as z:check(p,c,i,n,z)
            continue
        z=sample(p,c,i,n);check(p,c,i,n,z)
        with f.open('xb') as a:np.savez_compressed(a,**z)
        print('saved',j,i,'seconds',round(sum(z['seconds']),2),flush=True)
    finish(name)
def loadcell(p,r,j,extra=False):
    rows=[];c=p['cells'][j]
    for b,i,n in jobs(p):
        if b!=j:continue
        with np.load(r/path(j,i)) as a:
            check(p,c,i,n,a,extra)
            rows.append({t:a[t] for t in ['curves','hit','seconds','initial','boundary','peak','unit_error','sum_error']})
    return {t:np.concatenate([q[t] for q in rows]) for t in rows[0]}
def iq(x):return dict(estimate=x[0].tolist(),ci=np.quantile(x[1:],[.025,.975],axis=0).tolist())
def finite(t):return float(t) if math.isfinite(t) else None
def score():
    p=verify(name,True);r=trial(name);rng=np.random.default_rng(p['bootstrap'])
    rows=[];groups={True:[],False:[]};primary=[];updates=0;elapsed=0.
    for j,c in enumerate(p['cells']):
        x=loadcell(p,r,j);n=c['n'];N=c['T'];m=c['reps'];big=j>=2
        h=np.where(x['hit']<0,np.inf,x['hit']);t=h[:,:,1]
        v=np.linalg.norm(x['curves'][:,:,-1],axis=-1)
        pred=np.array([a['linear'] for a in c['forecast']]);omit=np.array(c['forecast'][0]['omit']);L=np.array(c['forecast'][0]['leading'])
        events=[]
        for k,z in enumerate(p['levels']):
            events.append(dict(level=z,hits=np.isfinite(h[:,:,k]).sum(0).tolist(),end=(v>=z).sum(0).tolist(),
                 predicted=pred[:,k,-1].tolist(),median=[finite(a) for a in np.median(h[:,:,k]/n,axis=0)]))
        idx=np.vstack([np.arange(m),rng.integers(0,m,(4000,m))])
        inc=np.isfinite(t).astype(float);obs=t[:,:,None]<=grid(c)
        f=((obs-pred[:,1,:])**2).mean(axis=2);o=((obs-omit)**2).mean(axis=2);l=((obs[:,0,:]-L)**2).mean(axis=1)
        data=np.column_stack([inc,(v>=.35),inc[:,0]-inc[:,1],inc[:,0]-inc[:,2],inc[:,0]-inc[:,3],inc[:,4]-inc[:,5],
              f.mean(1),o.mean(1),(f-o).mean(1),f[:,0],l,f[:,0]-l])
        q=data[idx].mean(1);groups[big].append(q)
        if big:primary.append(abs(q[0,:6]-pred[:,1,-1]))
        e=np.array([N-a['blocks'][-1][1] for a in c['arms']])
        rows.append(dict(n=n,T=N,sets=m,metrics=iq(q),events=events,early=(t<=e).sum(0).tolist(),
            unit_error=float(np.max(x['unit_error'])),sum_error=float(np.max(x['sum_error'])),seconds=float(x['seconds'].sum()),
            leading=L[-1],median_prediction=c['forecast'][0]['median'],lead_pulse=c['forecast'][3]['leading'][-1]))
        updates+=N*6*m;elapsed+=rows[-1]['seconds']
    err=[abs(v['events'][1]['median'][0]/v['median_prediction']-1.) if v['events'][1]['median'][0] is not None else np.inf for v in rows[2:]]
    names=[a+'_'+b for a in ['first','terminal'] for b in ['split','single','broken','short','weak','weak_single']]
    names+='gain_single gain_broken gain_short gain_weak finite omit diff split_finite leading diff_lead'.split()
    assert len(names)==len(groups[True][0][0])
    return dict(cells=rows,names=names,primary=iq(np.mean(groups[True],0)),stress=iq(np.mean(groups[False],0)),
        total=updates,runs=sum(c['reps']*6 for c in p['cells']),seconds=elapsed,
        mean_forecast_error=float(np.mean(primary)),mean_median_error=finite(np.mean(err)))
if __name__=='__main__':
    cmd=sys.argv[1]
    if cmd=='freeze':freeze(name,plan(),sources)
    elif cmd in ('run','resume'):run(cmd=='resume')
    elif cmd=='report':print(json.dumps(score(),indent=2))
    else:raise ValueError('freeze, run, resume or report')
