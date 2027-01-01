"""A label ordering selected from a signed growth coefficient on an even rank-four link."""
from pathlib import Path
import io,json,sys,subprocess,math
import numpy as np
from scipy.special import ndtr,ndtri
from ledger import begin,sha,trial,verify,freeze,finish,save
from evenlaw import formula,Inverse,prediction,summarize,exact_kernel,trigger,pair,constants
name='48-reflection'
sources=['src/even.py','src/evenlaw.py','src/even.cpp']

def clock(law,c,d,N,index,sd=None):
    pos,neg,_=law['groups']
    v=law['levels'][index];I=v['integral']
    if sd is None:sd=v['sd']
    grid=np.arange(1,N//d+1)*d
    active=np.maximum(0.,grid/d-(N/d)*neg['p'])
    level=.5*math.log(d)+I
    q=np.exp(level-c*pos['A']*active)/sd
    prob=np.where(active>0.,2.*ndtr(-q),0.)
    median=(N/d)*neg['p']+(level-math.log(ndtri(.75)*sd))/(c*pos['A'])
    return dict(path=prob.tolist(),by_end=float(prob[-1]),median=float(median))
def plan():
    c=.075;f=formula()
    inv=Inverse(f);q=inv.bands(c,112);simple=.925
    alt=inv.bands(c,160)
    np.testing.assert_allclose(alt,q,atol=2.e-11)
    assert len(q)==1
    levels=[1.60,1.,.10,.01]
    z=prediction(f,q,c,levels,18,72,181)
    refine=prediction(f,q,c,levels,28,110,301)
    p=dict(seed=93247054,init=64001029,validate=676861,tests=8192,resample=584007,c=c,f=f,bands=q,simple=simple,
         moments=constants(f),flow=z,more=refine,levels=levels,positive=summarize(f,[[-simple,simple]],c),
         arms=['growth last','growth first','arrival','absolute-value split'],cells=[],
         design='A correctly specified, rank-four even link with no linear readout. Single unit vector on the sphere, raw loss and normalized update, eta=.075/d throughout. At fixed c numerically compute where the conditional linear response c*A0(Y)-c^2*D(Y) is positive, using all branches of the even link on a quadrature domain. This uses known link information. No training pilot. Population moments and conditional field calculations were used to choose the link, c and comparison magnitude cutoff. The rule may access all N labels when choosing order but never the true direction. Hitting inside a sorted stream uses that full label pool. Count each original example once, including examples presented in the contracting part.',
         computation='All members of a matched set start at the identical isotropic unit row and receive the entire same list of labels. In dimensions 96 and 224 use full Gaussian vectors shared exactly across all four arms. At 512, 2048 and 6144 draw the hidden Gaussian coordinates Z, an independent normal in the current row plane and the chi-square length of the unused d-2 coordinates, shared by index across orders. This is exact in marginal law for normalized overlaps on each stream. The coupling of innovations in different moving frames does not represent identical raw inputs across arms, so keep both regimes separate. Store full weights only in the raw cells. First threshold crossing read at every update, time-course samples every d updates. Stop flags are failures and final success requires a valid state. Timings include all input generation and arm computations, excluding held-out evaluation.',
         trigger='The positive-gain set is a numerical approximation to the population supremum at the chosen c. Split into its complement followed by that set, reverse the two groups, keep arrival order, or put abs(Y)<=.925 last. Each partition is stable. The budget in each dimension uses the leading terminal .10 event law at probability .80 rounded up to a multiple of d. Forecast the growth-last CDF by the linear contraction equilibrium variance, extra noise after the switch and the nonlinear reciprocal drift integral. A miss of any event is censored at infinity. Include an ablation dropping the variance of the carried seed, plus a never forecast. Score by average Brier across checkpoints at .10, as well as terminal prediction error and incidence. Also report .01,1.0,1.6. Mean squared error conditional on the row is computed from the analytic Gaussian kernel; report final empirical MSE on independent draws in the full-vector cells.',
         hypotheses='Primary test on reduced marginal paths at 512,2048,6144. Average incidence (first passage of .10) within .12 of the nominal .80, median timing errors under .18 in mean relative absolute value, and growth-last Brier lower than never and omitting the carried equilibrium uncertainty. Final .10 successes should exceed arrival order by .45 and the absolute-value comparator by .2 or more on average in the three primary cells. On full shared-data clones expect the growth-last final success rate to exceed arrival order and report separately all misses. No claim of finite superiority over the reversed partition. Record whether early hits persist, timing of the switch and dimension trends. Use 4000 paired bootstrap draws per cell, equal weights within each regime, retain coupling. Fractions using a shared forecast slope are not independent tests of its derivation.')
    for j,(d,n,raw) in enumerate([(96,32,True),(224,24,True),(512,96,False),(2048,72,False),(6144,48,False)]):
        a=z['levels'][2]
        N=d*math.ceil((.5*math.log(d)+a['integral']-math.log(ndtri(.6)*a['sd']))/z['gain'])
        pos=z['groups'][0]
        sd=math.sqrt(c*pos['V']/(2.*pos['A']))
        table=[clock(z,c,d,N,i) for i in range(4)]
        c0=dict(d=d,raw=raw,reps=n,T=N,init=p['init']+j,seed=p['seed']+5000*j,eta=c/d,forecast=table,
                ablation=clock(z,c,d,N,2,sd),thresholds=[trigger(f,t) for t in levels])
        p['cells'].append(c0)
        print(d,n,raw,N,'forecast median / d',table[2]['median'],'incidence',table[2]['by_end'],'ablation',c0['ablation']['by_end'],flush=True)
    print('band',q,'coefficient',z['gain'],'refine',np.round([x['integral']-y['integral'] for x,y in zip(z['levels'],refine['levels'])],9),flush=True)
    return p

def start(c,i,n):
    rows=np.stack([np.random.default_rng([c['init'],j]).standard_normal(c['d']) for j in range(i,i+n)])
    return rows/np.linalg.norm(rows,axis=1)[:,None]
def jobs(p):
    for j,c in enumerate(p['cells']):
        for i in range(0,c['reps'],4):yield j,i,min(c['reps']-i,4)
def path(j,i):return f'cell{j}-{i:03d}.npz'
def validate(p,c,i,wt):
    a=[]
    for j,m in enumerate(wt):
        x=np.random.default_rng([p['validate'],c['d'],i+j]).standard_normal((p['tests'],c['d']))
        y=pair(x[:,0],p['f'])[0]
        a.append(np.mean((y[:,None]-pair(x@m.T,p['f'])[0])**2,axis=0))
    return np.asarray(a)
def check(p,c,k,n,z,extra=False):
    assert z['curves'].shape==(n,4,c['T']//c['d']) and int(z['seed'])==k+c['seed']
    assert z['hit'].shape==(n,4,4) and np.isfinite(z['curves']).all()
    assert np.all((z['hit']>=-1)&(z['hit']<=c['T']))
    np.testing.assert_array_equal(z['meta'][:,0],np.arange(k,k+n))
    assert np.all(z['meta'][:,1:]>=1) and np.all(z['meta'][:,1:]<c['T'])
    raw=c['raw']
    assert z['weights'].shape==(n,4,c['d'] if raw else 0)
    if raw:
        np.testing.assert_allclose(z['weights'][:,:,0],z['curves'][:,:,-1],atol=2.e-12)
        np.testing.assert_allclose(np.linalg.norm(z['weights'],axis=2),1.-z['bad'],atol=5.e-12)
        if extra:np.testing.assert_allclose(z['mse'],validate(p,c,k,z['weights']),atol=1.e-11)

def sample(p,c,k,n):
    d=c['d'];r=int(c['raw']);N=c['T'];m=N//d
    v=start(c,k,n)
    args=[1,p['f']['a'],*p['f']['p'],p['simple'],len(p['bands']),*np.asarray(p['bands']).ravel(),r,d,N,d,k,n,c['seed'],c['eta'],*c['thresholds'],*v.ravel()]
    a=subprocess.run(['work/even'],check=True,capture_output=True,text=True,input=' '.join(map(str,args))+'\n')
    z=np.loadtxt(io.StringIO(a.stdout),ndmin=2);assert z.shape==(n,4+4*(m+6+d*r)) and np.isfinite(z).all()
    s=z[:,3:-1].reshape(n,4,-1);w=s[:,:,m+6:]
    return dict(curves=s[:,:,:m],boundary=s[:,:,m],bad=s[:,:,m+1],hit=s[:,:,m+2:m+6].astype(int),weights=w,
        meta=z[:,:3],seconds=z[:,-1],seed=c['seed']+k,initial=v if r else v[:,0],mse=validate(p,c,k,w) if r else np.empty((n,0)))
def run(resume=False):
    if resume:
        p=verify(name);r=trial(name)
        assert not (r/'receipt.json').exists() and json.loads((r/'started.json').read_bytes())['forecast']==sha(r/'forecast.json')
    else:r,p=begin(name)
    for j,i,n in jobs(p):
        f=r/path(j,i);c=p['cells'][j]
        if resume and f.exists():
            with np.load(f) as a:check(p,c,i,n,a,True)
            continue
        z=sample(p,c,i,n);check(p,c,i,n,z)
        with f.open('xb') as h:np.savez_compressed(h,**z)
        print('saved',j,i,'seconds',round(sum(z['seconds']),2),'guards',int(z['bad'].sum()),flush=True)
    finish(name)
def loadcell(p,r,j,extra=False):
    rows=[];c=p['cells'][j]
    for i,k,n in jobs(p):
        if i!=j:continue
        with np.load(r/path(j,k)) as a:
            check(p,c,k,n,a,extra)
            rows.append({t:a[t] for t in ['curves','hit','seconds','meta','boundary','bad','mse']})
    return {t:np.concatenate([q[t] for q in rows]) for t in rows[0]}
def iq(x):return dict(estimate=x[0].tolist(),ci=np.quantile(x[1:],[.025,.975],axis=0).tolist())
def finite(t):return float(t) if math.isfinite(t) else None
def score():
    p=verify(name,True);r=trial(name)
    rng=np.random.default_rng(p['resample'])
    rows=[];elapsed=0.;guards=0;groups={True:[],False:[]};totals={True:0,False:0}
    for j,c in enumerate(p['cells']):
        x=loadcell(p,r,j);T=c['T'];d=c['d'];n=c['reps']
        raw=c['raw'];totals[raw]+=4*T*n;elapsed+=float(x['seconds'].sum());guards+=int(x['bad'].sum())
        risk=np.maximum(0.,2.-2.*exact_kernel(p['f'],x['curves'][:,:,-1]));ok=x['bad']==0
        samples=np.where(x['hit']<0,np.inf,x['hit']);end=(risk<=.1)&ok
        first=np.isfinite(samples[:,:,2]);fr=first.astype(float);fin=end.astype(float)
        grid=np.arange(d,T+1,d)
        events=[]
        for k,t in enumerate(p['levels']):
            z=c['forecast'][k]
            hits=samples[:,:,k]
            events.append(dict(level=t,hits=np.sum(np.isfinite(hits),axis=0).tolist(),success=np.sum((risk<=t)&ok,axis=0).tolist(),
                predicted=z['by_end'],median_prediction=z['median'],median=[finite(a) for a in np.median(hits/d,axis=0)]))
        obs=samples[:,0,2,None]<=grid[None,:]
        scores=np.column_stack([np.mean((obs-b)**2,axis=1) for b in
                    [c['forecast'][2]['path'],c['ablation']['path'],np.zeros(len(grid))]])
        data=np.column_stack([fr,fin,fin[:,0]-fin[:,2],fin[:,0]-fin[:,3],scores,
             scores[:,0]-scores[:,1],scores[:,0]-scores[:,2],first[:,0]&~end[:,0]])
        idx=np.vstack([np.arange(n),rng.integers(0,n,(4000,n))]);h=data[idx].mean(axis=1)
        groups[raw].append(h)
        rows.append(dict(d=d,n=n,raw=raw,T=T,events=events,metrics=iq(h),
              switch=(x['meta'][:,1]/T).mean().item(),switch_rms=float(np.mean(d*x['boundary'][:,0]**2)),
              terminal=risk.mean(0).tolist(),mse=x['mse'].mean(0).tolist() if raw else None,
              before=int(np.sum(samples[:,0,2]<=T-x['meta'][:,1])),seconds=float(x['seconds'].sum())))
    def stats(raw):
        er=[abs(z['events'][2]['median'][0]/z['events'][2]['median_prediction']-1.) if z['events'][2]['median'][0] is not None else np.inf for z in rows if z['raw']==raw]
        return dict(metrics=iq(np.mean(groups[raw],axis=0)),raw=raw,updates=totals[raw],
                median_error=finite(np.mean(er)),runs=4*sum(v['n'] for v in rows if v['raw']==raw))
    return dict(cells=rows,full=stats(True),reduced=stats(False),total=sum(totals.values()),seconds=elapsed,stops=guards,
        names='hit_last hit_first hit_iid hit_mag final_last final_first final_iid final_mag gain_iid gain_mag brier brier_noseed brier_never delta_noseed delta_never relapse'.split())
if __name__=='__main__':
    cmd=sys.argv[1]
    if cmd=='freeze':freeze(name,plan(),sources)
    elif cmd in ('run','resume'):run(cmd=='resume')
    elif cmd=='report':print(json.dumps(score(),indent=2))
    else:raise ValueError('freeze, run, resume or report')
