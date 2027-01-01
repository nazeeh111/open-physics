"""Pair-order intervention and non-oracle advance warning with identical unordered data."""
import math,sys,json,time,subprocess,io
import numpy as np
from ledger import begin,trial,freeze,finish,verify,save,sha
from orderlaw import codebook,values,constant,forecasts,warning,alarm
name='44-reorder'
sources=['src/affinelaw.py','src/affinefilter.py','src/orderlaw.py','src/reorder.py','src/reorder.cpp']

def initial(d,reps,rho,seed):
    return np.random.default_rng(seed).normal(0.,rho/math.sqrt(d),size=(reps,2*d+2))
def plan():
    p=dict(seed=96430135,init=85901194,rho=.5,H=.17,validation=7286484,tests=8192,resample=648482,
         blocks=440,levels=[.2,.35,.50],code=codebook(6,.25),cells=[],
         role='Prospective test of time ordering with a code based on ABBA versus BAAB. This is a controlled intervention with buffered pairs and a known decoder of the label alphabet. It is separate from the conjecture for unmodified independent SGD. The output mean is always one. No training pilot or learned calibration. Parameters come from comparing analytic velocities, with H near the maximizer of c^2 times the controlled instability exponent. All thresholds and alarm rules are fixed before training.',
         data='Standard Gaussian input, hidden bit B=1 if absolute first projection exceeds one. Sample uniformly one of the 32 code integers in 0..63 whose Hamming parity is B. A positive affine scale of the integer is the amplitude. Use a fair random sign, scale amplitude to unit second moment and add one. The first five conditional amplitude moments match exactly and epsilon is independent. All clones start with the same full iid weights and use exactly the same complete label and example stream within each repetition. Every example is used once per clone. One-example simultaneous SGD in a rotated basis. Width two, shared affine activation.',
         policy='Each pair is evaluated at the current pre-pair difference direction by each clone separately. Decode B and epsilon from observed labels only. Form h=eps1 eps2 sign(P1 P2) (B2-B1), with P the difference-row projection. Forward swaps iff h<0, neutral never swaps, reverse swaps iff h>0. The neutral and reverse arms are negative controls. Ties preserve original order. The policy does not know the teacher direction. The raw unordered moments and all initial predictions agree across clones. Finite guards are failures, with zero pair accuracy and zero angle thereafter. Report guards and wall time including Gaussian input generation and all monitoring in C++.',
         observation='Record every d^2 examples. Primary level .35 of squared difference-row cosine. Timestamp the first recorded threshold crossing, including time zero, retaining never hits as infinite. Also report .20 and .50 plus sustainability at three checks. Terminal transfer uses a fresh sign-agreement problem on 8192 pairs per matched set. Measured source risk is exact Gaussian expected squared error conditional on the state by the affine formula. Report last 20 observed risks excluding invalid states. Include visible-vector agreement and final radii. Equal-weight dimension estimates with 4000 paired resamples within each dimension.',
         alarm='In all arms compute the mean of B*(P^2-1)/(2 phi(1)) over a trailing window rounded to ceil(48/sqrt(d)) blocks. This uses only labels, the normalized response difference and existing training examples before applying either update of each pair. The frozen multiplier compensates the linear growth over the short window. First reaching 1/sqrt(d) issues an alarm. Use the prespecified forward lead time from the amplitude equation. The same sensor is diagnostic in the other arms. Score all false alarms by horizon separately. A genuine warning must strictly precede the true .35 hit. A late or missed warning is counted as such. Score time MAE only on genuinely early hits, and also include event probability scores on all paths.',
         hypotheses='At .35 the forward incidence exceeds .60 and each other arm remains below .20 overall. Terminal forward pair agreement exceeds neutral by over .04. The last-20 source risk differs from neutral by less than .10 in absolute value. Average conditional CDF Brier on forward .35 beats never crossing. Report prior vs conditional scores separately. The non-oracle alarm should precede at least .75 of all forward hits and occur on fewer than .25 of all neutral runs. Among genuinely early forward hits the alarm should improve mean timing absolute error over a fixed prior median for that dimension. Include probability forecasts and errors of the slow law even for controls and identify all failures. Only forward ordering is hypothesized to learn. No cost comparison to a direct supervised bit estimator is claimed.')
    z=constant(p['H'],p['rho'],p['code']);p['law']=z
    print('law',z,flush=True)
    for i,(d,n) in enumerate([(48,32),(80,24)]):
        w=initial(d,n,p['rho'],p['init']+i)[:,2+d:];m0=w[:,0]/np.linalg.norm(w,axis=1)
        grid=np.arange(1,p['blocks']+1)
        f=forecasts(d,z,m0,grid,p['levels'])
        control=[dict(level=t,prior=np.zeros_like(grid).tolist(),
                    initial_hits=int(sum(m0*m0>=t))) for t in p['levels']]
        a=warning(d,z,p['blocks'],.35)
        p['cells'].append(dict(d=d,reps=n,seed=p['seed']+i*10000,init=p['init']+i,m0=m0.tolist(),
             times=(d*d*grid).tolist(),forward=f,control=control,sensor=a))
        print(d,n,'incidence',f[1]['prior'][-1],'median',f[1]['median'],'warning lead',a['lead'],flush=True)
    return p
def jobs(p):
    for k,c in enumerate(p['cells']):
        for j in range(0,c['reps'],2):yield k,j,min(2,c['reps']-j)
def batch(p,c,j,n):
    d=c['d'];code=p['code'];t=p['blocks']
    init=initial(d,c['reps'],p['rho'],c['init'])[j:j+n]
    w=init[:,d+2:]
    np.testing.assert_allclose(w[:,0]/np.linalg.norm(w,axis=1),c['m0'][j:j+n],atol=2.e-14)
    args=[1,code['count'],code['scale'],code['span'],d,c['seed'],j,n,t,p['law']['c']/d,*init.ravel()]
    start=time.perf_counter()
    q=subprocess.run(['work/reorder'],text=True,input=' '.join(map(str,args))+'\n',check=True,capture_output=True)
    elapsed=time.perf_counter()-start
    z=np.loadtxt(io.StringIO(q.stdout),ndmin=2)
    assert z.shape==(n,1+3*9*t+3*(2*d+2)) and np.isfinite(z).all()
    assert np.array_equal(z[:,0],np.arange(j,j+n))
    curve=z[:,1:1+27*t].reshape(n,t,3,9).transpose(0,2,1,3)
    weights=z[:,1+27*t:].reshape(n,3,2*d+2)
    assert np.max(curve[:,1,:,8])==0
    return curve,weights,elapsed
def group(k,j):return f'group{k:02d}-{j:03d}.npz'
def transfer(p,k,j,d,wt,hist):
    out=[]
    for i,row in enumerate(wt):
        x=np.random.default_rng([p['validation'],k,j+i]).standard_normal((2*p['tests'],d))
        def pair(w):
            z=x@w
            return float(np.mean((z[::2]*z[1::2]>=0.)==(x[::2,0]*x[1::2,0]>=0.)))
        b=[]
        for l,a in enumerate(row):
            if hist[i,l,-1,0]:b.append([0.,0.]);continue
            w=a[2+d:];u=a[2:2+d];v=a[0]*u+a[1]*w
            assert abs(w[0]/np.linalg.norm(w)-hist[i,l,-1,1])<2.e-12
            assert abs(v[0]/np.linalg.norm(v)-hist[i,l,-1,6])<2.e-12
            b.append([pair(w),pair(v)])
        out.append(b)
    return np.array(out)
def run(resume=False):
    if resume:
        p=verify(name);r=trial(name)
        assert not (r/'receipt.json').exists()
        assert json.loads((r/'started.json').read_bytes())['forecast']==sha(r/'forecast.json')
    else:r,p=begin(name)
    for k,j,n in jobs(p):
        c=p['cells'][k];path=r/group(k,j)
        if resume and path.exists():
            with np.load(path) as a:
                assert a['curve'].shape==(n,3,p['blocks'],9) and int(a['seed'])==c['seed']+j
                assert np.array_equal(transfer(p,k,j,c['d'],a['weights'],a['curve']),a['pair'])
            continue
        hist,wt,elapsed=batch(p,c,j,n)
        scores=transfer(p,k,j,c['d'],wt,hist)
        with path.open('xb') as f:np.savez_compressed(f,curve=hist,weights=wt,seconds=elapsed,seed=c['seed']+j,pair=scores)
        print('saved',k,j,'seconds',round(elapsed,3),'guards',int(hist[:,:,-1,0].sum()),flush=True)
    finish(name)
def loadcell(r,p,k,validate=False):
    rows=[];scores=[];cost=0.
    for a,j,n in jobs(p):
        if a!=k:continue
        with np.load(r/group(k,j)) as v:
            if validate:np.testing.assert_array_equal(v['pair'],transfer(p,k,j,p['cells'][a]['d'],v['weights'],v['curve']))
            rows.append(v['curve']);scores.append(v['pair']);cost+=float(v['seconds'])
    return np.concatenate(rows),np.concatenate(scores),cost
def first(u,t,sustain=False):
    ok=u>=t
    if sustain:ok=ok[:,:-2]&ok[:,1:-1]&ok[:,2:]
    return np.where(ok.any(1),ok.argmax(1),np.inf)
def median(x):
    m=np.median(x)
    return float(m) if np.isfinite(m) else None
def iq(x):return dict(point=x[0].tolist(),ci=np.quantile(x[1:],[.025,.975],axis=0).tolist())
def score():
    p=verify(name,True);r=trial(name)
    rng=np.random.default_rng(p['resample'])
    grid=np.arange(1,p['blocks']+1);records=[];boots=[];timing=[];stops=0;cost=0.;updates=0
    for k,c in enumerate(p['cells']):
        v,pair,elapsed=loadcell(r,p,k)
        d=c['d'];n=c['reps'];cost+=elapsed
        stops+=int(v[:,:,-1,0].sum());updates+=d*d*p['blocks']*n*3
        m0=np.array(c['m0']);idx=np.vstack([np.arange(n),rng.integers(0,n,(4000,n))])
        cell=dict(d=d,reps=n,arms=[]);times=[];alarms=[];risks=[]
        for j in range(3):
            y=v[:,j]
            M=np.column_stack([m0,y[:,:,1]])**2
            events=[]
            for l,t in enumerate(p['levels']):
                t0=first(M,t);t3=first(M,t,True)
                obs=t0[:,None]<=grid
                if j==0:
                    ref=c['forward'][l];cond=np.array(ref['conditional']);prior=np.array(ref['prior'])
                else:
                    prior=np.array(c['control'][l]['prior']);cond=np.repeat((m0*m0>=t)[:,None],len(grid),axis=1).astype(float)
                scores=np.column_stack([np.mean((obs-pred)**2,axis=1) for pred in (cond,prior,np.zeros_like(prior))])
                events.append(dict(level=t,hits=int(np.isfinite(t0).sum()),sustained=int(np.isfinite(t3).sum()),median=median(t0),
                      predicted=float(prior[-1]),median_forecast=c['forward'][l]['median'] if not j else None,
                      brier=scores.mean(0).tolist(),sustained_median=median(t3)))
                if l==1:
                    times.append(t0)
                    if not j:brier=scores
            a,forecast,value=alarm(d,p['law'],c['sensor'],y[:,:,7])
            alarms.append(a)
            true=times[-1];early=(a<true)&np.isfinite(true)
            valid=y[:,-20:,0]==0
            risk=(y[:,-20:,5]*valid).sum(1)/np.maximum(1.,valid.sum(1));risks.append(risk)
            if not j:
                prior=np.full(n,c['forward'][1]['median'])
                # Timing errors are restricted to successful strictly early warnings.
                err=np.stack([forecast[early]-true[early],prior[early]-true[early],true[early]-a[early]],axis=1)
                timing.append(err)
                if len(err):
                    alarm_mae=float(np.mean(abs(err[:,0])));prior_mae=float(np.mean(abs(err[:,1])))
                else:alarm_mae=None;prior_mae=None
                cell.update(early_mae=alarm_mae,prior_mae=prior_mae,locked_lead=c['sensor']['lead'])
            cell['arms'].append(dict(events=events,alarms=int(sum(np.isfinite(a))),early_hits=int(sum(early)),
              false_alarms=int(sum(np.isfinite(a)&~np.isfinite(true))),late_or_missed=int(sum(np.isfinite(true)&~early)),
              last_R=float(np.mean(M[:,-1])),radius=float(np.median(np.sqrt(y[:,-1,2]))),
              risk=float(np.mean(risk[valid.any(1)])) if valid.any() else None,swaps=float(y[:,:,8].mean()*2/d**2),
              pair=float(pair[:,j,0].mean()),visible=float(pair[:,j,1].mean()),stops=int(sum(y[:,-1,0]))))
        hit=np.isfinite(np.column_stack(times));seen=np.isfinite(np.column_stack(alarms))
        success=(alarms[0]<times[0])&hit[:,0]
        contrast=np.column_stack([hit,seen,success,hit[:,0].astype(float)-hit[:,1],hit[:,0].astype(float)-hit[:,2],
           pair[:,0,0]-pair[:,1,0],pair[:,0,0]-pair[:,2,0],pair[:,0,0]-pair[:,0,1],
           risks[0]-risks[1],brier,brier[:,0]-brier[:,1],brier[:,0]-brier[:,2]])
        boot=contrast[idx].mean(axis=1)
        boots.append(boot);records.append(cell)
    est=np.mean(boots,axis=0)
    totals=np.column_stack([est,est[:,6]/np.maximum(1.e-9,est[:,0])])
    err=np.concatenate(timing)
    return dict(cells=records,groups=sum(c['reps'] for c in p['cells']),networks=3*sum(c['reps'] for c in p['cells']),
          updates=updates,stops=stops,seconds=cost,summary=iq(totals),
          metrics='hit_order hit_neutral hit_reverse alarm_order alarm_neutral alarm_reverse early hit_gain hit_reverse_gain transfer_gain transfer_reverse_gain hidden_gain risk_change Bconditional Bprior Bnever cond_prior cond_never warned_fraction'.split(),
          early_count=len(err),pooled_timing_mae=np.mean(abs(err[:,:2]),axis=0).tolist() if len(err) else None,
          early_lead=float(np.median(err[:,2])) if len(err) else None,
          paired_timing_mae=np.mean([[c['early_mae'],c['prior_mae']] for c in records],axis=0).tolist()
              if all(c['early_mae'] is not None for c in records) else None)
if __name__=='__main__':
    cmd=sys.argv[1]
    if cmd=='freeze':freeze(name,plan(),sources)
    elif cmd in ('run','resume'):run(cmd=='resume')
    elif cmd=='report':print(json.dumps(score(),indent=2))
    else:raise ValueError('freeze, run, resume or report')
