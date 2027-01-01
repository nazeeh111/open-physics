"""Response of clones with the same predictor but distinct layer imbalance."""
import numpy as np
import math,subprocess,io,sys,time,json
from pathlib import Path
from ledger import verify,sha,trial,begin,finish,save,freeze
from wordlaw import teacher,conditional,coeff,predict,words,asymptote
name='47-word'
sources=['src/wordlaw.py','src/word.cpp','src/word.py']
def plan():
    f=teacher();M=conditional(f)
    p=dict(seed=9570231,init=21004113,resample=6470557,teacher=f,moments=M.tolist(),keep=2,
        gauges=[.65,.8,1.,1.25],depths=[1,2,3],duration=1.2,blocks=[list(words(j)) for j in (1,2,3)],cells=[],
        role='Independent prospective test of layer imbalance and complementary words after deriving the short-duration response. All rates, scalings and length were chosen by analytic conditional flows before stochastic runs. Finite-time predictions integrate the full conditional field. Terms of the short-duration series are secondary comparisons, not used in place of the finite-time forecast. The only learned variables are one input row and one output scalar. This experiment measures response on a new task, not fitting the nonlinear label.',
        setup='One hidden linear neuron predicts a times w dot X. The state at each scale has w=rho v and a=1/rho with the same random unit v across all 56 clones in that case. Thus the initial function, all outputs and source loss agree up to roundoff, with no hidden-angle input. The homogeneous initialization is isotropic. Fresh Gaussian X and the fixed rank-five odd residual target. A means abs(Y)>1, B its complement. Stable partition by this bit into two lists. The positive word at depth one is AB and its partner BA. Recursively concatenate the two complementary words to make the next positive one and swap them for the other. At depth n divide each list into 2^(n-1) consecutive chunks, with boundaries at integer floors of the corresponding fractions. Assign these chunks cyclically to occurrences for all possible common rotations. Every clone gets exactly the same examples, each once. No input or label is edited. Only the order or parameter balance changes. Update both weights with the same old residual at c/d throughout without a projection. No use of theta in the ordering.',
        measurement='Compute the contrast between the two words in the final visible output projected on the hidden axis, a w dot theta. First average over cyclic assignments within a set. Then report cell means and 4000 paired bootstrap intervals over independent datasets retaining rotations, gauges and both words. Use no duplicated examples to count independent units. Report also hidden cosine, output norm, source risk, imbalance and the first (unaveraged) rotation. Full final vectors are kept for the first two independent sets of each design cell, with all model coefficients and reduced observables otherwise. A guard is a failure recorded with zero statistics. Never silently rerun.',
        hypotheses='Use d=384 as the primary sign challenge at both step coefficients. At depth 1 expect a negative contrast at .65 and .80 and positive contrast at 1.25. At depth 2 expect positive at .65, negative at the balanced initialization 1, positive at 1.25, and a sign switch at .80 from positive at c=.2 to negative at c=.4. Expect the full-field mean absolute error for depth 1 and 2 together to be lower than that of the zero contrast and the no-curvature c=0 flow. Secondary challenge is a depth-3 sign switch at .65 from negative to positive as c doubles, with other depth-3 signs exploratory. Report all signs even near zero and repeat at d=128. Quantify finite-step sensitivity to the choice of mean equation. No significance filtering. Intervals are pointwise, including for cells close to zero.')
    for i,(d,c,n) in enumerate([(128,.2,112),(128,.4,112),(384,.2,64),(384,.4,64)]):
        steps=round(p['duration']*d/c)
        rec=dict(d=d,c=c,reps=n,N=steps,eta=c/d,init=p['init']+i,seed=p['seed']+i*1000,full=[],no_curvature=[],refined=[],leading=[],predicted_states=[])
        for r in p['gauges']:
            rec['leading'].append(asymptote(M,c,r,p['duration']).tolist())
            q=[predict(M,c,r,p['duration'],j,96) for j in p['depths']]
            rec['full'].append([float(u[1]) for u in q])
            rec['predicted_states'].append([u[0].tolist() for u in q])
            rec['no_curvature'].append([float(predict(M,0.,r,p['duration'],j,96)[1]) for j in p['depths']])
            rec['refined'].append([float(predict(M,c,r,p['duration'],j,192)[1]) for j in p['depths']])
        p['cells'].append(rec)
        print(d,c,n,steps,'forecast',np.round(rec['full'],6).tolist(),'step change',np.max(abs(np.array(rec['full'])-rec['refined'])),flush=True)
    return p
def init(c,k,n):
    z=np.stack([np.random.default_rng([c['init'],i]).standard_normal(c['d']) for i in range(k,k+n)])
    return z/np.linalg.norm(z,axis=1)[:,None]
def chunks(p):
    for i,c in enumerate(p['cells']):
        for k in range(0,c['reps'],8):yield i,k,min(c['reps']-k,8)
def fname(i,k):return f'cell{i}-{k:03d}.npz'
def batch(p,c,k,n):
    f=p['teacher'];d=c['d'];m=len(p['gauges'])
    v=init(c,k,n)
    args=[1,d,c['N'],k,n,c['seed'],c['eta'],f['a'],f['b'],f['p'],f['sd'],m,p['keep'],*p['gauges'],*v.ravel()]
    tic=time.perf_counter()
    s=subprocess.run(['work/word'],input=' '.join(map(str,args))+'\n',text=True,capture_output=True,check=True)
    elapsed=time.perf_counter()-tic
    sums=[];rows=[];meta=[]
    for i,line in enumerate(s.stdout.splitlines(),k):
        z=np.fromstring(line,sep=' ')
        assert int(z[0])==i and np.isfinite(z).all()
        meta.append(z[:2])
        x=z[2:].reshape(7,2,m,5+d*(i<p['keep']))
        sums.append(x[:,:,:,:5])
        if i<p['keep']:rows.append(x[:,:,:,5:])
    return dict(summaries=np.stack(sums),initial=v,meta=np.array(meta),
                full=np.stack(rows) if rows else np.empty((0,7,2,m,d)),seconds=elapsed,seed=c['seed']+k)
def check(p,c,k,n,x):
    z=x['summaries'];width=len(p['gauges'])
    assert z.shape==(n,7,2,width,5) and int(x['seed'])==c['seed']+k
    assert np.isfinite(z).all() and np.isfinite(x['full']).all()
    np.testing.assert_allclose(x['initial'],init(c,k,n),atol=4.e-14)
    np.testing.assert_allclose(z[...,1]*z[...,2],z[...,4],atol=1.e-12)
    u=x['full'];q=len(u)
    assert q==max(0,min(n,p['keep']-k))
    if q:
        np.testing.assert_allclose(u[...,0],z[:q,...,1],atol=2.e-13)
        np.testing.assert_allclose(np.sum(u[...,1:]**2,axis=-1),z[:q,...,3],atol=5.e-12)
    assert min(x['meta'][:,1])>=4 and max(x['meta'][:,1])<=c['N']-4
def run(resume=False):
    if not resume:r,p=begin(name)
    else:
        p=verify(name);r=trial(name)
        assert not (r/'receipt.json').exists() and json.loads((r/'started.json').read_text())['forecast']==sha(r/'forecast.json')
    for i,k,n in chunks(p):
        path=r/fname(i,k);c=p['cells'][i]
        if resume and path.exists():
            with np.load(path) as v:check(p,c,k,n,v)
            continue
        z=batch(p,c,k,n)
        check(p,c,k,n,z)
        with path.open('xb') as f:np.savez_compressed(f,**z)
        print('saved',i,k,round(z['seconds'],2),'guards',int(z['summaries'][...,0].sum()),flush=True)
    finish(name)
def read(p,r,j):
    rows=[];t=0.;meta=[]
    for i,k,n in chunks(p):
        if i!=j:continue
        with np.load(r/fname(i,k)) as a:
            check(p,p['cells'][i],k,n,a)
            rows.append(a['summaries']);t+=float(a['seconds']);meta.append(a['meta'])
    return np.concatenate(rows),np.concatenate(meta),t
def roll(q):
    return np.stack([q[:,a:b].mean(axis=1) for a,b in [(0,1),(1,3),(3,7)]],axis=-1)
def score():
    p=verify(name,True);r=trial(name)
    rng=np.random.default_rng(p['resample']);cost=0.;dsets=[];stops=0;updates=0;examples=0
    for j,c in enumerate(p['cells']):
        z,m,t=read(p,r,j)
        cost+=t;stops+=int(z[...,0].sum());n=len(z)
        examples+=n*c['N'];updates+=56*n*c['N']
        s,a,h,v=[z[...,k] for k in range(1,5)]
        radius=h+s*s
        cosine=s/np.sqrt(np.maximum(radius,1.e-30));B=radius-a*a
        norm=a*a*radius;risk=1.+norm
        pred=np.array(c['full']);raw=v[:,:,0]-v[:,:,1];D=roll(raw)
        info={key:roll(row).mean(0).tolist() for key,row in [('cosine',cosine),('norm2',norm),('risk',risk),('imbalance',B)]}
        boot=rng.integers(0,n,(4000,n))
        obs=D.mean(0);means=D[boot].mean(1)
        def mae(f):
            return np.mean(abs(obs-np.asarray(f)),axis=0).tolist()
        def loss(f):
            return np.mean(abs(means[:,:,:2]-np.asarray(f)[:,:2]),axis=(1,2))
        err=loss(pred)
        contrasts={k:np.quantile(err-loss(v),[.025,.975]).tolist() for k,v in
                   [('zero',np.zeros_like(pred)),('noc',c['no_curvature']),('lead',c['leading'])]}
        dsets.append(dict(d=c['d'],c=c['c'],reps=n,controls=info,pA=float(m[:,1].mean()/c['N']),
                  forecast=c['full'],observed=obs.tolist(),original=raw[:,[0,1,3]].mean(0).T.tolist(),
                  sd=D.std(axis=0,ddof=1).tolist(),unaveraged_sd=raw[:,[0,1,3]].std(axis=0,ddof=1).T.tolist(),
                  ci=np.quantile(means,[.025,.975],axis=0).tolist(),signs=int(sum((np.sign(obs)==np.sign(pred)).ravel())),
                  errors={'full':mae(pred),'zero':mae(0.),'no_curvature':mae(c['no_curvature']),'leading':mae(c['leading'])},
                  primary_error_contrast=contrasts))
    return dict(cells=dsets,groups=sum(q['reps'] for q in p['cells']),stops=stops,
         networks=56*sum(q['reps'] for q in p['cells']),full_models=p['keep']*56*len(p['cells']),updates=updates,
         distinct=examples,seconds=cost)
if __name__=='__main__':
    cmd=sys.argv[1]
    if cmd=='freeze':freeze(name,plan(),sources)
    elif cmd in ('run','resume'):run(cmd=='resume')
    elif cmd=='report':print(json.dumps(score(),indent=2))
    else:raise ValueError('freeze, run, resume or report')
