"""External-seed trial of the affine projection correction. No fitted inputs."""
import io,json,math,subprocess,sys,time,os
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import ndtr
from ledger import begin,trial,freeze,verify,finish,sha,save
from affinelaw import signal,transient,coeff,joint
from affinefilter import projected,corrected
name='43-gramclock'
sources=['src/affinelaw.py','src/affinefilter.py','src/affinegram.cpp','src/gramclock.py']

def prior(d,reps,rho,seed):
    rows=[]
    for i in range(reps):
        x=np.random.default_rng([seed,i]).normal(size=2*d+2)*rho/math.sqrt(d)
        a,b=x[:2];u=x[2:d+2];w=x[d+2:]
        R=w@w;r=math.sqrt(R)
        rows.append([a,u@u,b/r,u@w/r,u[0],w[0]/r,R])
    return np.array(rows)
def short(f,tau):
    H=f['H'];Q=f['Q'];A=f['a']
    def ode(t,y):
        R,L,V,W=y
        q=coeff(H,Q,R)
        return [-f['S']*R*(1.-H/(R+A*A)),q['g'],math.exp(-2*L)*projected(H,Q,R),
                 math.exp(-2*L)*q['noise']]
    z=solve_ivp(ode,(0.,tau),[f['rho']**2,0.,0.,0.],rtol=3.e-12,atol=1.e-14,method='DOP853')
    assert z.success
    R,L,v,w=map(float,z.y[:,-1])
    return dict(tau=tau,radius=R,gain=math.exp(L),corrected=v,original=w)
def plan():
    p=dict(seed=78764895,init=34985023,H=.275,rho=.5,blocks=175,early=20,levels=[.15,.35,.50],
      resample=748318,cells=[],
      rationale='A quadratic observable correcting the mean angle also contributes same-example noise. This was noticed in the proof after freezing trial 42 and before reading its outcome statistics. This new test has different teachers, step constant, dimensions, and all-new random weights and examples. The prespecified contrast is projected versus unprojected angular innovations. No outcome fitting.',
      scheme='Rao-Blackwell reduction is not used to replace random training steps. Sample the exact marginal Markov transition of the affine SGD Gram statistics with independent Gaussian projections on theta, n perpendicular to theta and the remainder of u, and an independent chi-square norm on the d-3 unused coordinates. Each step updates the joint scalar statistics of both rows and both output weights. This gives equality in law for this probe and loss under Gaussian input. It cannot reconstruct individual vectors or their performance on fixed nongeneric data. Each repetition starts from full iid weights. We store all the scalar checkpoints and initial Gram states and no full model from this simulation. An independent algebraic test compares a full-dimensional sample and a projected sample with the same random example.',
      scoring='Every replicate receives a primary early evaluation after 20 d^2 examples. The innovation is sqrt(d) times the difference between the signed cosine divided by the deterministic gain and its initial value. Use the projected and original variances as two zero-mean Gaussian forecasts. Report the ratio of mean squared innovation to predicted variance, 80 percent central interval coverage, mean signed innovation, and the paired negative log score contrast, equally weighting dimensions. All predictions use analytic inputs. Also evaluate the first specified long replicates at the exact first recorded crossing of each squared alignment level. Include initialization, check every d^2 steps up to 175 d^2, retain never hit as infinity, score CDF by mean Brier on grid positions 1 to 175. Evaluate both formulas and the unconditional projected prior. No outcome-selected long subset. Code guards count as failures, set later angle to zero and report counts. All 95 percent intervals use 4000 within-dimension matched resamples. Running time includes the C++ simulator per batch, excluding estimation and forecasting.',
      hypotheses='Primary mean Gaussian log loss lower after the same-example noise correction. Mean squared innovation to corrected variance ratio in [.7,1.3] and closer to one than the old formula. Expect 80 percent interval coverage in [.72,.88] overall. On the long subset the corrected conditional forecast should beat the corrected unconditional Brier for .35 and the never-hit rule. Report its score against the original variance formula without requiring improvement. Record complete time resolution and dimension-wise results. Paired log scores are primary. First-passage results are secondary.')
    for j,(d,a,w,k,reps,long) in enumerate([(128,.5,9.,7,128,36),(192,.75,10.,9,96,24),(256,.4,8.,5,80,20)]):
        f=signal(a,w,k)
        new=corrected(p['H'],f['Q'],p['rho']);old=transient(p['H'],f['Q'],p['rho'])
        assert new['g']>0
        e=short(new,new['c']**2*p['early'])
        grid=np.arange(1,p['blocks']+1)
        u=prior(d,reps,p['rho'],p['init']+j)
        c=dict(d=d,reps=reps,long=long,init=p['init']+j,seed=p['seed']+j*5000,target=f,
             new=new,old=old,early=e,initial=u.tolist(),forecasts={})
        for method,table in [('new',new),('old',old)]:
            c['forecasts'][method]=joint(table,d,p['levels'],grid,u[:long,5])
        p['cells'].append(c)
        print(d,k,reps,long,'early',e,'P.35',c['forecasts']['new'][1]['pop'][-1],'median',c['forecasts']['new'][1]['median'],flush=True)
    return p
def jobs(p):
    for j,c in enumerate(p['cells']):
        for first,last,t in ((0,c['long'],p['blocks']),(c['long'],c['reps'],p['early'])):
            for start in range(first,last,4):
                yield j,start,min(last-start,4),t
def batch(c,start,n,t):
    d=c['d'];f=c['target'];k=c['new']['c']
    args=[1,d,n,start,t,c['seed'],k/d,f['a'],f['w'],f['sd'],len(f['polynomial']),*f['polynomial']]
    args.extend(np.array(c['initial'])[start:start+n].ravel())
    before=time.perf_counter()
    proc=subprocess.run(['work/affinegram'],text=True,capture_output=True,input=' '.join(map(str,args))+'\n',check=True)
    clock=time.perf_counter()-before
    z=np.loadtxt(io.StringIO(proc.stdout),ndmin=2)
    assert z.shape==(n,1+8*t) and np.isfinite(z).all()
    assert np.array_equal(z[:,0],np.arange(start,start+n))
    return z[:,1:].reshape(n,t,8),clock
def filename(j,start):
    return 'group%02d-%03d.npz'%(j,start)
def run(resume=False):
    if not resume:r,p=begin(name)
    else:
        r=trial(name);p=verify(name)
        assert not (r/'receipt.json').exists()
        assert json.loads((r/'started.json').read_bytes())['forecast']==sha(r/'forecast.json')
    for j,start,n,t in jobs(p):
        c=p['cells'][j]
        path=r/filename(j,start)
        if resume and path.exists():
            with np.load(path) as v:
                assert v['curve'].shape==(n,t,8) and np.isfinite(v['curve']).all() and float(v['seconds'])>0.
                assert int(v['seed'])==c['seed']+start
            continue
        hist,elapsed=batch(c,start,n,t)
        with path.open('xb') as f:np.savez_compressed(f,curve=hist,seconds=elapsed,seed=c['seed']+start)
        print('saved',j,start,n,t,'in',round(elapsed,2),flush=True)
    finish(name)
def readall(r,p,j):
    short=[];long=[];seconds=0.
    for i,start,n,t in jobs(p):
        if i!=j:continue
        with np.load(r/filename(i,start)) as a:
            z=a['curve'];seconds+=float(a['seconds'])
            assert z.shape==(n,t,8) and int(a['seed'])==p['cells'][j]['seed']+start
            short.append(z[:,p['early']-1])
            if t==p['blocks']:long.append(z)
    return np.vstack(short),np.vstack(long),seconds
def interval(t):
    return dict(estimate=t[0].tolist(),ci=np.quantile(t[1:],[.025,.975],axis=0).tolist())
def score():
    p=verify(name,True);r=trial(name)
    grid=np.arange(1,p['blocks']+1);rng=np.random.default_rng(p['resample'])
    rows=[];boots=[];bs=[];elapsed=0.;count=0;updates=0;invalid=0
    for j,c in enumerate(p['cells']):
        z,v,s=readall(r,p,j);elapsed+=s
        d=c['d'];n=c['reps'];l=c['long'];count+=n
        updates+=d*d*(l*p['blocks']+(n-l)*p['early'])
        bad=int(v[:,-1,0].sum()+z[l:,0].sum());invalid+=bad
        m0=np.array(c['initial'])[:,5]
        e=c['early'];a=e['corrected'];b=e['original']
        err=math.sqrt(d)*(z[:,6]/e['gain']-m0)
        u=err**2
        logdiff=.5*(math.log(a/b)+u*(1./a-1./b))
        rec=np.column_stack([err,u,u/a,u/b,(np.abs(err)<=1.2815515655446*math.sqrt(a)),
                      (np.abs(err)<=1.2815515655446*math.sqrt(b)),logdiff])
        idx=np.vstack([np.arange(n),rng.integers(0,n,(4000,n))])
        m=rec[idx].mean(axis=1)
        m=np.column_stack([m,np.abs(m[:,2]-1)-np.abs(m[:,3]-1)])
        boots.append(m)
        h=np.column_stack([m0[:l],v[:,:,6]])**2
        events=[]
        for i,level in enumerate(p['levels']):
            ok=h>=level;t=np.where(ok.any(1),ok.argmax(1),np.inf)
            hit=t[:,None]<=grid
            s=c['forecasts']['new'][i];o=c['forecasts']['old'][i]
            errs=np.column_stack([np.mean((hit-np.asarray(a))**2,axis=1) for a in
                      (s['conditional'],s['pop'],o['conditional'],np.zeros_like(grid))])
            if i==1:
                sel=np.vstack([np.arange(l),rng.integers(0,l,(4000,l))])
                bs.append(np.column_stack([errs,errs[:,0]-errs[:,1],errs[:,0]-errs[:,2],errs[:,0]-errs[:,3]])[sel].mean(axis=1))
            med=np.median(t)
            events.append(dict(level=level,hit=int(sum(np.isfinite(t))),incidence=float(np.mean(np.isfinite(t))),
                   forecast=s['pop'][-1],original=o['pop'][-1],brier=errs.mean(0).tolist(),
                   median=float(med) if np.isfinite(med) else None,forecast_median=s['median']))
        rows.append(dict(d=d,reps=n,long=l,rank=c['target']['rank'],stops=bad,events=events,early=interval(m),
             raw=a,unprojected=b,final=float(np.mean(h[:,-1])),predicted=c['new']['fixed']))
    return dict(cells=rows,total=count,long=sum(c['long'] for c in p['cells']),updates=updates,seconds=elapsed,stops=invalid,
        early_columns='signed squared corrected_ratio original_ratio cover_corrected cover_original loss_difference absolute_calibration_difference'.split(),
        early=interval(np.mean(boots,axis=0)),brier_columns='new prior old never new_prior new_old new_never'.split(),
        brier=interval(np.mean(bs,axis=0)))
if __name__=='__main__':
    cmd=sys.argv[1]
    if cmd=='freeze':freeze(name,plan(),sources)
    elif cmd in ('run','resume'):run(cmd=='resume')
    elif cmd=='report':print(json.dumps(score(),indent=2))
    else:raise ValueError('freeze, run, resume or report')
