"""Prospective clock test in an affine network on three deterministic tasks."""
import math,sys,time,subprocess,io,csv,json
from pathlib import Path
import numpy as np
from ledger import verify,trial,sha,freeze,begin,finish,save
from affinelaw import signal,transient,joint
name='42-affine'
sources=['src/affine.py','src/affine.cpp','src/affinelaw.py']

def initial(d,reps,scale,seed):
    rng=np.random.default_rng(seed)
    return rng.normal(0.,scale/math.sqrt(d),size=(reps,2*d+2))
def plan():
    p=dict(seed=78233147,init=3754621,rho=.5,valid=793527,bootstrap=623044,tests=4096,blocks=160,levels=[.15,.35,.60],
      role='Prospective test of the singular affine limit of the two-unit mechanism. All arm choices derive from analytic moments and the leading acquisition clock. No training data or outcomes entered this choice. The shape of the link and the regime differ from studies 40 and 41. This test concerns an internal feature and a fresh pair task. An affine predictor cannot solve the original nonlinear regression.',
      protocol='For each group draw the 2d+2 iid N(0,.25/d) parameters in the orthogonal sum and difference basis, equivalent to iid entries in the original basis. Initial projections determine one conditional clock. In every arm use the same full initial weights and entire Gaussian input sequence. Each example is used once. Arms 0, 1 and 2 use the identical labels. The last two arms change only the link from the reference arm 0. Every teacher has mean one and unit nonconstant variance. High-pass analytic targets have ranks 7, 9 and 7. The first latent coordinate is fixed for evaluation. It is never supplied to the gradient algorithm. There is no feedback or adaptive measurement. No training pilot.',
      model='Two neurons sigma(x)=1/sqrt(2)+x. Simultaneous old-parameter SGD at eta=c/d for all 2d+2 weights. Store coefficients in orthogonal rotated coordinates to preserve small row differences. Compute individual Gaussian dot products and all weight updates in double precision. No compressed simulator is used in this experiment. Numerical guards count as failures. Keep trajectories before any failure, assign zero transfer and no subsequent hits. Exclude invalid source scores and report their count.',
      measurement='Record at initialization and every d^2 examples. Score the first crossing of squared cosine in the hidden difference row, including time zero. Include the same events requiring three consecutive checks as a sensitivity analysis. The primary level is .35. For timing compare the median time to first recorded crossing, retaining infinity for censoring. Score the first-crossing CDF by mean Brier over the 160 future checks with equal weights across groups. Include a variant conditional on signed projection at initialization, an unconditional population clock and a never-crosses rule. Report all levels .15,.35,.60. Evaluate final agreement of hidden and visible linear outputs with the pair rule on new Gaussian pairs and by exact angles. Use mean source squared error and normal energy over the last 20 checks, excluding invalid states. The C++ guards, structure, formulas, cost and every numerical forecast are frozen with this specification.',
      hypotheses='In the three d groups the reference arm 0 should reach .35 in over .75 of runs and exceed arm 2 and arm 4 in terminal squared cosine by over .30 on average. At least 1.5 times faster than the smaller step in arm 1 in the pooled .35 population median (infinity counts as censoring). Within d the predicted median relative errors on arm 0 should average under .30. Test whether the threshold crossing distribution conditional on initialization beats the unconditional clock and never crossing in integrated Brier score for .35 across all arms. The same-rank opposite sign channel in arm 4 should have .35 incidence below .10. Report secondary results on arm 3, the two other levels, raw test accuracy, equal-budget pair transfer at 80 checks, the source-risk and energy approximations, numerical failures and wall time. Estimate uncertainties by 2000 resamples of entire five-arm tuples within dimension. These are comparisons of equal-architecture learners under common streams. No speed claim against all other procedures.',
      arms=[],cells=[])
    p['targets']=[signal(1.,14.,7),signal(.25,10.,9),signal(.15,8.,7,True)]
    for desc,i,H in [('reference',0,.25),('small',0,.125),('large',0,.425),('rank9',1,.25),('opposite',2,.25)]:
        p['arms'].append(dict(id=desc,target=i,**transient(H,p['targets'][i]['Q'],p['rho'])))
    for j,(d,reps) in enumerate([(32,32),(64,32),(96,20)]):
        wt=initial(d,reps,p['rho'],p['init']+j)
        w=wt[:,2+d:];m=w[:,0]/np.linalg.norm(w,axis=1)
        grid=np.arange(1,p['blocks']+1)
        fore=[joint(v,d,p['levels'],grid,m) for v in p['arms']]
        cell=dict(d=d,reps=reps,seed=p['seed']+j*10000,init=p['init']+j,m0=m.tolist(),
                  times=(grid*d*d).tolist(),forecasts=fore)
        p['cells'].append(cell)
        print(d,reps,'predicted .35 medians and incidence',[(round(f[1]['median'],2) if f[1]['median'] is not None else None,round(f[1]['pop'][-1],3)) for f in fore],flush=True)
    return p
def linkstr(f):
    return [f['a'],f['w'],f['sd'],int(f['outer']),len(f['polynomial']),*f['polynomial']]
def sample(p,c):
    d=c['d'];n=c['reps'];k=len(p['arms']);t=p['blocks']
    w0=initial(d,n,p['rho'],c['init'])
    w=w0[:,2+d:];m=w[:,0]/np.linalg.norm(w,axis=1)
    np.testing.assert_allclose(m,c['m0'],atol=1.e-14)
    args=[1,d,len(p['targets']),k,n,t,c['seed']]
    for f in p['targets']:args.extend(linkstr(f))
    for a in p['arms']:args.extend([a['target'],a['c']/d])
    args.extend(w0.ravel())
    start=time.perf_counter()
    run=subprocess.run(['work/affine'],text=True,check=True,capture_output=True,input=' '.join(map(str,args))+'\n')
    elapsed=time.perf_counter()-start
    z=np.loadtxt(io.StringIO(run.stdout))
    assert z.shape==(n,1+k*t*9+k*(2*d+2)) and np.isfinite(z).all()
    assert np.array_equal(z[:,0],np.arange(n))
    hist=z[:,1:1+k*t*9].reshape(n,t,k,9).transpose(0,2,1,3)
    wt=z[:,1+k*t*9:].reshape(n,k,2*d+2)
    return hist,wt,elapsed
def pairedrow(x,q):
    v=x@q
    return np.mean((v[::2]*v[1::2]>=0)==(x[::2,0]*x[1::2,0]>=0))
def run():
    r,p=begin(name);timing=[];rows=[];final={}
    for i,c in enumerate(p['cells']):
        d=c['d'];hist,wt,elapsed=sample(p,c)
        final[str(i)]=wt;timing.append(elapsed)
        with (r/f'cell_{i}.npz').open('xb') as f:np.savez_compressed(f,curve=hist,weights=wt)
        for j in range(c['reps']):
            x=np.random.default_rng([p['valid'],i,j]).standard_normal((p['tests']*2,d))
            for l in range(len(p['arms'])):
                y=hist[j,l,-1];a=wt[j,l]
                if y[0]==0.:
                    w=a[2+d:];u=a[2:2+d];v=a[0]*u+a[1]*w
                    assert abs(w[0]/np.linalg.norm(w)-y[1])<3.e-12
                    assert abs(v[0]/np.linalg.norm(v)-y[7])<3.e-12
                    pair,visible=pairedrow(x,w),pairedrow(x,v)
                else:pair,visible=0.,0.
                rows.append([i,d,j,l,c['m0'][j],*y,pair,visible])
        print('trained',d,'replicates',c['reps'],'seconds',round(elapsed,3),'stops',int(hist[:,:,-1,0].sum()),flush=True)
    with (r/'models.npz').open('xb') as f:np.savez_compressed(f,**final)
    with (r/'outcomes.csv').open('x') as f:
        wr=csv.writer(f);wr.writerow('cell d rep arm m0 fail m squared_radius q energy a risk visible_m parallel hidden_pair visible_pair'.split())
        wr.writerows(rows)
    save(r/'timing.json',timing);finish(name)

def hit(m0,m,level,need=1):
    ok=np.column_stack([m0,m])**2>=level
    if need==3:ok=ok[:,:-2]&ok[:,1:-1]&ok[:,2:]
    return np.where(ok.any(axis=1),np.argmax(ok,axis=1),np.inf)
def med(v):
    x=np.median(v)
    return float(x) if np.isfinite(x) else None
def interval(t):
    return dict(estimate=t[0].tolist(),ci=np.quantile(t[1:],[.025,.975],axis=0).tolist())
def exact(m):
    return .5+2.*(np.arcsin(np.clip(m,-1.,1.))/math.pi)**2
def score():
    p=verify(name,True);r=trial(name)
    data=np.loadtxt(r/'outcomes.csv',delimiter=',',skiprows=1)
    grid=np.arange(1,p['blocks']+1)
    rng=np.random.default_rng(p['bootstrap']);boots=[];pooled=[]
    out=[];er=[]
    for i,c in enumerate(p['cells']):
        hist=np.load(r/f'cell_{i}.npz')['curve']
        n,k=hist.shape[:2];m0=np.array(c['m0'])
        raw=data[data[:,0]==i].reshape(n,k,-1)
        assert np.array_equal(hist[:,:,-1,:],raw[:,:,5:14])
        idx=np.vstack([np.arange(n),rng.integers(0,n,(2000,n))])
        m=hist[:,:,:,1];briers=[];stats=[]
        group=dict(d=c['d'],reps=n,arms=[])
        for j,arm in enumerate(p['arms']):
            events=[]
            for l,level in enumerate(p['levels']):
                F=c['forecasts'][j][l]
                obs=hit(m0,m[:,j],level)
                ok=np.isfinite(obs)
                sustained=hit(m0,m[:,j],level,3)
                observed=(obs[:,None]<=grid).astype(float)
                scores=np.column_stack([np.mean((observed-F[key])**2,axis=1) for key in ('conditional','pop')]
                                       +[np.mean(observed,axis=1)])
                events.append(dict(g=level,observed=int(ok.sum()),sustained=int(np.isfinite(sustained).sum()),
                     median=med(obs),forecast=F['median'],predicted=F['pop'][-1],cond=float(np.mean(np.asarray(F['conditional'])[:,-1])),
                     brier=scores.mean(0).tolist(),sustained_median=med(sustained)))
                if l==1:
                    briers.append(scores)
                    if j==0:er.append(float(abs(med(obs)/F['median']-1.)) if med(obs) is not None else None)
                    if j<=1:stats.append(obs)
            tail=hist[:,j,-20:];keep=tail[:,:,0]==0
            end=hist[:,j,-1]
            obs_m=end[:,1];act=end[:,0]==0.
            def validmean(pos):
                return float(tail[:,:,pos][keep].mean()) if keep.any() else None
            rec=dict(id=arm['id'],events=events,stops=int(sum(~act)),alignment=float(np.mean(obs_m**2)),
                visible=float(np.mean(end[:,7]**2)),hidden_pair=float(raw[:,j,14].mean()),visible_pair=float(raw[:,j,15].mean()),
                exact_hidden=float(np.mean(exact(obs_m)*act)),exact_visible=float(np.mean(exact(end[:,7])*act)),
                energy=validmean(4),energy_pred=arm['H'],risk=validmean(6),risk_pred=arm['S'],pred_asymptote=arm['fixed'],
                radius=float(np.median(np.sqrt(end[:,2]))),pair80=float(np.mean(exact(m[:,j,79])*(hist[:,j,79,0]==0.))))
            group['arms'].append(rec)
        out.append(group);pooled.append(np.column_stack(stats))
        err=np.mean(briers,axis=0)
        x=m[:,:,-1]**2
        ok=hist[:,:,-1,0]==0
        def hitfrac(j):return np.isfinite(hit(m0,m[:,j],.35)).astype(float)
        mid=exact(m[:,:,79])*(hist[:,:,79,0]==0.)
        contrasts=np.column_stack([err,err[:,0]-err[:,1],err[:,0]-err[:,2],
           hitfrac(0),hitfrac(2),hitfrac(4),x[:,0]-x[:,2],x[:,0]-x[:,4],mid[:,0]-mid[:,1],
           raw[:,0,14]-raw[:,0,15],x[:,0]-hist[:,0,-1,7]**2])
        boots.append(contrasts[idx].mean(axis=1))
    total=np.vstack(pooled);m1,m2=[med(q) for q in total.T]
    return dict(cells=out,groups=len(data)//len(p['arms']),networks=len(data),stops=int(sum(data[:,5])),
          updates=sum(c['times'][-1]*c['reps']*len(p['arms']) for c in p['cells']),
          seconds=sum(json.load(open(r/'timing.json'))),
          metric_names=['Bconditional','Bprior','Bnever','cond_prior','cond_never','hit_ref','hit_large','hit_opposite',
               'align_ref_large','align_ref_opposite','pair80_ref_small','hidden_visible_pair','hidden_visible_alignment'],
          metrics=interval(np.mean(boots,axis=0)),reference_mean_median_error=float(np.mean(er)) if None not in er else None,
          reference_median=m1,small_median=m2,ratio=m2/m1 if m2 is not None and m1 else None)
if __name__=='__main__':
    cmd=sys.argv[1]
    if cmd=='freeze':freeze(name,plan(),sources)
    elif cmd=='run':run()
    elif cmd=='report':print(json.dumps(score(),indent=2))
    else:raise ValueError('freeze, run or report')
