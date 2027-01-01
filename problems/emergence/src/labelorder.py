"""Frozen experiment on nonlinear source prediction from a single label partition."""
import sys,subprocess,json,math,time,io
from pathlib import Path
import numpy as np
from ledger import verify,freeze,trial,sha,begin,finish,save
from labelclock import signal,link,moments,propagate
from labelmoments import tilted,skill,correlation

name='46-labelorder'
sources=['src/label.cpp','src/labelclock.py','src/labelmoments.py','src/labelorder.py']
def first(ok,need=1):
    if need==3:ok=ok[...,2:]&ok[...,1:-1]&ok[...,:-2]
    return np.where(ok.any(axis=-1),ok.argmax(axis=-1)+1,np.inf)
def header(f):return [f['a'],len(f['c']),*f['c']]
def init(p,c,i):
    z=np.random.default_rng([p['init'],c['index'],i]).normal(size=(2,c['d']))
    return z/np.linalg.norm(z,axis=1)[:,None]
def finite(x):return float(x) if np.isfinite(x) else None
def time_of(ids,grid):
    return np.where(np.isfinite(ids),np.asarray(grid)[np.minimum(ids-1,len(grid)-1).astype(int)],np.inf)
def forecasts(p,c,tab):
    grid=np.array(c['times'])*c['eta']
    steps=c['eta']*c['prefix'];z=[]
    for j in range(3):
        states,ends=propagate(tab,c['c'],p['gamma'],grid[-1],0. if j==2 else steps,j==1,grid=grid)
        risk=skill(c['teacher'],*states.T)
        z.append(dict(m=states[:,0].tolist(),linear=states[:,1].tolist(),nonlinear=states[:,2].tolist(),risk=risk.tolist(),
                      primary=finite(first(risk<=p['goal'],3)),align=finite(first(states[:,0]**2>=.5,3)),
                      final=float(risk[-1]),ends=ends.tolist()))
    l=c['contrast']
    m=abs(l)*np.sqrt(np.asarray(c['times'])/c['d'])
    m=m/np.sqrt(1.+m*m)
    a=skill(c['teacher'],m,0.,1.)
    z.append(dict(m=m.tolist(),risk=a.tolist(),primary=finite(first(a<=p['goal'],3)),final=float(a[-1])))
    return z
def plan():
    p=dict(init=236822,seed=15428725,validation=264408,bootstrap=826745,checks=210,phase=150.,total=210.,
        gamma=.70,goal=.10,levels=[.25,.10,.01],tests=8192,arms=['small labels first','large labels first','arrival order','direct contrast'],cells=[],
        role='A new source-risk study after trials of internal transfer. All tasks have an unknown random Gaussian direction, with a supplied bounded matched activation and a trainable linear and nonlinear coefficient. Unlike the affine experiments the predictor can fit the target. The intervention sorts one prefix by a scalar predicate on the observed label and processes the rest in arrival order. Each example is used for exactly one ordinary projected stochastic gradient update per learner. No feedback uses the direction or the hidden alignment. This is a projected, reordered algorithm and is not an iid SGD counterexample.',
        selection='No stochastic training pilot. Numerical cases, label thresholds and rates were selected after comparing population moments and the deterministic conditional flows. Include two negative regimes (a high step coefficient and a split with weak signal), as well as two rank-five spectra with opposite conditional high-label orientation. No fitting on outcomes. Correct and original angular variance experiments are not input data.',
        design='One random teacher direction and independent random initial direction per coupled set. Initial linear readout is 1, nonlinear parameter 0. All labels are deterministic. The same raw sequence and weights feed the large-first, small-first and arrival-order arms. After each gradient the input row is normalized. Relative scale .70 is built into the nonlinear feature at every step. The simulator regenerates the same prefix once, verifying labels bit-for-bit, to apply the stable partitions without duplicate gradients or a full buffer of input vectors. Array entries are double precision. The separate direct estimator normalizes the running sum of X Y sign(abs(Y)-cut), taking the population sign of the contrast as auxiliary information. It applies the supplied nonlinear link with no readout fitting. It sees the data in arrival order. Compare its source risk as an efficient non-neural baseline.',
        score='At every check evaluate the population risk by the analytic bivariate Gaussian kernel, the signed cosine, the linear readout and the effective scaled nonlinear readout. Primary event is population mean squared error <= .10 for three successive checks, timestamp the first of the three. Report .25 and .01, first single hit, terminal risks, independent 8192-input MSE, squared cosine .50 for three checks, predicted signs and internal coefficients. Timing is given in update checks about one unit of eta times updates apart. For sample access conservatively charge at least the full initial buffer for either sorted learner. Nonfinite failures are latched, count as failures thereafter with no late success. Record recorded seconds including RNG and all strategies. Use 4000 coupled resamples of the entire set within dimension, equal weight per design cell. No imputation for noncrossing time medians. Scores that require valid terminal values must report invalid counts.',
        hypotheses='Primary four positive cells use the same step across all arms. Predict final MSE <= .10 in over 70% for large-first, under 15% in arrival order, pairing to a reduction of at least .55 in mean final risk. Expect large-first faster at .10 than small-first in at least three positive cells and mean relative error below .45 for its four cell medians. The forecast uses the Gaussian conditional flow starting at zero angle, identical in each cell. A missing primary median counts as failure of the timing hypothesis. Expect at least 75% of all terminal signs in the positive large-first arm to match the frozen orientation. Report both weak-predicate and high-step stress cells against the full trajectories, with primary negative prediction of final mean risk over .25 for the large-first arm in each. These are empirical forecasts of a finite system, especially sensitive at hard saturation. Explicitly compare the compensated direct rule at the same counts and disclose any failure to beat it. Forecasts using update time must not be reported as data costs.',
        numerics='Conditional Gaussian quadrature integrates over the true label groups. Use an independent analytic tilted moment recurrence in the other direction. Cubic interpolation on 241 signed angles and 26 nodes per smooth truncated interval. Report sensitivity to 321 angles and 34 nodes in trajectory, primary times and final risk. Unit-sphere cosine integration overshoots of at most one part in a million are clipped at the mathematical boundary. This forecast calculation never uses a training stream.')
    config=[(64,16,5,.65,1.24,.065,'primary'),(160,12,5,.65,1.24,.065,'primary'),
            (96,16,5,1.60,1.28,.065,'primary'),(128,14,7,1.60,1.35,.045,'primary'),
            (128,12,7,1.60,1.35,.13,'high step'),(96,14,7,.82,1.42,.065,'weak split')]
    cache={}
    for j,(d,n,k,a,t,h,r) in enumerate(config):
        f=signal(k,a);eta=h/d;cap=round(p['total']/eta);pref=round(p['phase']/eta)
        times=np.arange(1,p['checks']+1)*cap//p['checks']
        mom=moments(f,t,48);prob=mom[0,0];contrast=mom[1,0]*mom[1,1]-mom[0,0]*mom[0,1]
        c=dict(index=j,d=d,reps=n,teacher=f,c=h,threshold=t,eta=eta,seed=p['seed']+j*1000,
               prefix=pref,T=cap,times=times.tolist(),probability=float(prob),contrast=float(contrast),moments=mom.tolist(),role=r)
        key=(k,a,t)
        if key not in cache:
            cache[key]=tilted(f,t,26,241),tilted(f,t,34,321)
        base,ref=cache[key]
        x=forecasts(p,c,base);y=forecasts(p,c,ref)
        c['forecasts']=x
        c['sensitivity']=dict(trajectory=max(float(np.max(abs(np.asarray(x[j][q])-y[j][q]))) for q in ['risk','m'] for j in range(3)),
                  primary=[v['primary'] for v in y],terminal=[v['final'] for v in y])
        p['cells'].append(c)
        print(j,r,d,n,'cap',cap,'primary',[(f['primary'],round(f['final'],5),round(f['m'][-1],4)) for f in x],
              'fine',c['sensitivity'],flush=True)
    return p
def batches(p):
    for j,c in enumerate(p['cells']):
        for k in range(0,c['reps'],2):yield j,k,min(2,c['reps']-k)
def fname(j,k):return f'cell{j:02d}-{k:03d}.npz'
def validate(p,c,k,theta,models):
    n=len(theta);res=[]
    for i in range(n):
        x=np.random.default_rng([p['validation'],c['index'],k+i]).normal(size=(p['tests'],c['d']))
        y=link(x@theta[i],c['teacher'])[0];w=models[i,:,2:];linear=models[i,:,0];nonlinear=models[i,:,1]
        u=x@w.T;z=linear*u+nonlinear*link(u,c['teacher'])[0]
        res.append(np.mean((y[:,None]-z)**2,axis=0))
    return np.array(res)
def simulate(c,k,n,p):
    f=c['teacher'];d=c['d'];T=p['checks']
    args=[1,*header(f),d,k,n,c['T'],c['prefix'],T,c['seed'],c['threshold'],c['eta'],p['gamma'],*c['times']]
    initstates=np.array([init(p,c,k+i) for i in range(n)])
    for theta,w in initstates:args.extend([*theta,1.,0.,*w])
    v=subprocess.run(['work/label'],check=True,capture_output=True,text=True,input=' '.join(map(str,args))+'\n')
    z=np.loadtxt(io.StringIO(v.stdout),ndmin=2)
    span=4*T+d+2
    assert z.shape==(n,4+3*span+T+d+1) and np.isfinite(z).all()
    np.testing.assert_array_equal(z[:,0],np.arange(k,k+n))
    a=z[:,4:4+3*span].reshape(n,3,span)
    curve=a[:,:,:4*T].reshape(n,3,T,4)
    wt=a[:,:,4*T:].copy();wt[:,:,1]*=p['gamma']
    sign=math.copysign(1.,c['contrast'])
    direc=sign*z[:,-d-1:-1]
    direc=direc/np.linalg.norm(direc,axis=-1)[:,None]
    m=sign*z[:,4+3*span:-d-1]
    path=np.concatenate([curve,np.stack([0.*m,m,0.*m,0.*m+1.],axis=-1)[:,None]],axis=1)
    models=np.concatenate([wt,np.column_stack([np.zeros(n),np.ones(n),direc])[:,None]],axis=1)
    theta=initstates[:,0]
    np.testing.assert_allclose(path[:,:,-1,1],np.einsum('ijk,ik->ij',models[:,:,2:],theta),atol=5.e-12)
    np.testing.assert_allclose(path[:,:,-1,2:],models[:,:,:2],atol=2.e-14)
    mse=validate(p,c,k,theta,models)
    return dict(path=path,models=models,initial=initstates,mse=mse,meta=z[:,:4],seconds=z[:,-1],seed=c['seed']+k)
def check(batch,p,c,k,n):
    assert batch['path'].shape==(n,4,p['checks'],4) and int(batch['seed'])==c['seed']+k
    assert np.isfinite(batch['path']).all() and np.isfinite(batch['mse']).all()
    np.testing.assert_allclose(batch['initial'],[init(p,c,k+i) for i in range(n)],atol=2.e-13)
    np.testing.assert_array_equal(batch['meta'][:,0],np.arange(k,k+n))
    np.testing.assert_allclose(batch['path'][:,:,-1,1],np.einsum('ijk,ik->ij',batch['models'][:,:,2:],batch['initial'][:,0]),atol=5.e-12)
    np.testing.assert_allclose(batch['mse'],validate(p,c,k,batch['initial'][:,0],batch['models']),atol=1.e-11)
def run(resume=False):
    if resume:
        p=verify(name);r=trial(name)
        assert not (r/'receipt.json').exists()
        assert json.loads((r/'started.json').read_bytes())['forecast']==sha(r/'forecast.json')
    else:r,p=begin(name)
    for j,k,n in batches(p):
        dest=r/fname(j,k);c=p['cells'][j]
        if resume and dest.exists():
            with np.load(dest) as a:check(a,p,c,k,n)
            continue
        v=simulate(c,k,n,p)
        with dest.open('xb') as f:np.savez_compressed(f,**v)
        print('saved',j,k,round(v['seconds'].sum(),2),'fail',int(sum(v['path'][:,:,-1,0].ravel())),flush=True)
    finish(name)
def loadcell(p,r,j,revalidate=False):
    a=[];sec=0.
    for i,k,n in batches(p):
        if j!=i:continue
        with np.load(r/fname(i,k)) as v:
            if revalidate:check(v,p,p['cells'][j],k,n)
            a.append([v[q] for q in ['path','mse','meta','initial']]);sec+=v['seconds'].sum()
    return *[np.concatenate(u,axis=0) for u in zip(*a)],float(sec)
def iq(u):return dict(estimate=u[0].tolist(),ci=np.quantile(u[1:],[.025,.975],axis=0).tolist())
def score():
    r=trial(name);p=verify(name,True);out=[];cost=0.;updates=0;guards=0;group=[];er=[];wins=0
    rng=np.random.default_rng(p['bootstrap'])
    for i,c in enumerate(p['cells']):
        a,mse,meta,start,elapsed=loadcell(p,r,i);n=c['reps'];updates+=c['T']*n
        cost+=elapsed;guards+=int(a[:,:,-1,0].sum())
        ok=a[:,:,:,0]==0;M=a[:,:,:,1]
        true=skill(c['teacher'],M,a[:,:,:,2],a[:,:,:,3])
        event=(true<=p['goal'])&ok
        hits=first(event,3)
        steps=time_of(hits,c['times'])
        data=steps.copy();data[:,:2]=np.maximum(data[:,:2],float(c['prefix']))
        final=event[:,:,-1];Q=np.where(ok[:,:,-1],true[:,:,-1],np.nan)
        armout=[]
        for l,fb in enumerate(c['forecasts']):
            med=finite(np.median(hits[:,l]))
            signed=np.sign(fb['m'][-1]);orient=((np.sign(M[:,l,-1])==signed)&ok[:,l,-1])
            e=[]
            for level in p['levels']:
                zz=(true[:,l]<=level)&ok[:,l]
                e.append(dict(level=level,hits=int(np.isfinite(first(zz)).sum()),sustained=int(np.isfinite(first(zz,3)).sum()),final=int(sum(zz[:,-1]))))
            s=ok[:,l,-1]
            armout.append(dict(forecast=fb['primary'],median=med,median_updates=finite(np.median(steps[:,l])),median_access=finite(np.median(data[:,l])),
               expected_terminal=fb['final'],terminal=float(Q[s,l].mean()) if np.any(s) else None,
               heldout=float(mse[s,l].mean()) if np.any(s) else None,events=e,valid=int(sum(s)),correct_sign=int(orient.sum()),final_hits=int(final[:,l].sum()),
               mean_m=float(M[:,l,-1].mean()),mean_m2=float((M[:,l,-1]**2).mean()),
               mean_coeff=a[:,l,-1,2:].mean(0).tolist(),align_time=finite(np.median(first((M[:,l]**2>=.5)&ok[:,l],3))),
               align_pred=fb.get('align'),trajectory_R_mae=float(np.mean(abs(true[:,l].mean(0)-np.array(fb['risk']))))))
        if c['role']=='primary':
            high=armout[1];low=armout[0]
            er.append(abs(high['median']/high['forecast']-1.) if high['median'] is not None and high['forecast'] else None)
            wins+=int(np.median(hits[:,1])<np.median(hits[:,0]))
            sign=(np.sign(M[:,1,-1])==np.sign(c['forecasts'][1]['m'][-1]))&ok[:,1,-1]
            mat=np.column_stack([final,sign,np.nan_to_num(Q,nan=0.),np.nan_to_num(Q[:,2]-Q[:,1],nan=0.),
               np.minimum(steps,c['T'])/c['T'],np.minimum(data,c['T'])/c['T']])
            idx=np.vstack([np.arange(n),rng.integers(0,n,(4000,n))]);group.append(mat[idx].mean(axis=1))
        out.append(dict(d=c['d'],k=c['teacher']['k'],decay=c['teacher']['a'],c=c['c'],role=c['role'],reps=n,arms=armout,
                    sample_cost=c['T'],prefix=c['prefix'],lower_fraction=float(np.mean(meta[:,1])/c['prefix'])))
    aggregate=np.mean(group,axis=0)
    return dict(cells=out,sets=sum(c['reps'] for c in p['cells']),networks=sum(c['reps']*3 for c in p['cells']),
               examples=updates,gradient_updates=updates*3,seconds=cost,stops=guards,
               primary_metrics='hit_low hit_high hit_arrival hit_direct sign_high risk_low risk_high risk_arrival risk_direct risk_gain update_low update_high update_arrival update_direct access_low access_high access_arrival access_direct'.split(),
               primary=iq(aggregate) if guards==0 else None,faster=math.floor(wins),mean_error=float(np.mean(er)) if None not in er else None)
if __name__=='__main__':
    cmd=sys.argv[1]
    if cmd=='freeze':freeze(name,plan(),sources)
    elif cmd in ('run','resume'):run(cmd=='resume')
    elif cmd=='report':print(json.dumps(score(),indent=2))
    else:raise ValueError('freeze, run, resume or report')
