"""Pre-training selection. A pilot is over before fresh source networks are trained."""
import sys,io,json,subprocess,math,time
from pathlib import Path
import numpy as np
from scipy.special import ndtr
import choice_law as law
from choice_public import statistics,choose
from ledger import verify,begin,now,trial,freeze,save,finish,sha

name='51-choice'
sources=['src/choice.cpp','src/choice.py','src/choice_public.py','src/choice_law.py','src/wordlaw.py']
def plan():
    p=dict(lam=.90,levels=[.62,.70,.78],arch=['linear','normalized tanh'],rates=[1.,.65],
         horizons=[4,11],checks=88,validation=128,tests=4096,validation_cut=.70,alpha=.68,bootstrap=2779389,
         policies=['concentrated','equal split'],cells=[],
         channel='Two independent unknown unit vectors in two independent Gaussian views of the same dimension. Each source probe samples a fresh view and returns the exact signed projection. The future target probe contains two fresh independent views and one fair-marginal sign with conditional mean .90 times a bounded binary function of only one hidden coordinate. The active view is chosen once per matched set with equal probabilities. The known binary link has first Hermite degree k=2,3,5. No initial orientation, task identity, future data or training state enters the forecast.',
         choice='Total pilot count N set from a .68 critical prediction, rounded. Put a=round(k N/(k+1)) source probes entirely on the first view, then N-a target probes. Compare with a split floor(a/2),ceil(a/2) using matched data. Source summaries are normalized sums of input times projection. Their squared correlations are computable from the labels and those sums. Use only the projections on these summary axes and the new target labels in a compressed likelihood, predicting which single source will transfer. The two decisions must not share their statistics. All models start from scratch, with no pilot update or fitted features. Full and reduced cells have different roles.',
         designs='Full d=96,176,256 with a different k at each d. Independent teacher and starting vector, physically generated raw source and target examples, overlapping source probes and common binary labels across pilot designs. Three anchor sizes at d=262144 for the primary critical prediction. At d=4096 test .60,1,1.35 times the pilot budget. These larger cells are calibration experiments alone. They simulate the exact joint law for the compressed observations, including the correlation between the two nested first-view source estimates. They do not train models. Storage includes scalar likelihood terms, energies, decisions and timing. The pilot sampler is deterministic from the recorded seeds. Freeze both the plan before probes and the per-set decisions and probabilities before future training or scoring.',
         clocks='Full cases, two sources times two networks. The zero-start linear regressor uses ordinary least mean squares at 1/d for 4d updates. The tanh regressor starts on the unit sphere, targets tanh of the source label and normalizes the row after each gradient at .65/d for 11d updates. They share source streams across architectures from the beginning. The fixed downstream binary rule is applied to the trained unit direction and the corresponding fresh test view. Population accuracy for a wrong view is exactly one half. For the correct view compute it by the bivariate Gaussian sign kernel. First passage at every update and final success are separate. Predict a hit by the cap at .70 on each selected network with the compressed posterior confidence. A single pass of the population equation determines the conditional hit time on the correct view. Censor non-events at infinity. Include .62 and .78 and all couplings in the report. These predictions are made before the future source streams.',
         budget='Report the fixed-budget secondary policy of training the chosen source first. If accuracy on 128 independent target pairs is below .70, spend an equal budget on the other source and take the larger validation score, ties to the first. Score on 4096 other pairs with no overlap. Compare against trying a fair random source first, analytically averaging the two choices using exactly the same validation and test observations. Charge all N pilot probes plus validation once, even when sharing examples between compared policies. Report source updates, accessed individual views counting two per target pair, and loss separately. Exclude the final independent test from both arms. Time includes sampling and measurements. No claim of optimal finite compute or per-accuracy speedup.',
         testspec='Primary calibration on the three equally weighted d=262144 cells. Expect mean absolute deviation from the concentrated asymptotic accuracy below .06, gain over equally splitting sources at least .045, Brier for identity below .25 and calibration-in-the-large within .04 of observed accuracy. The held-out .60 and 1.35 budgets are stress tests with higher incidence predicted at the latter. In full cells compare source identity and population event probabilities to .5, with mean concentrated choice above .55, pooled event Brier below .25, conditional median timing mean relative error below .10 at .70 on the six cell/architecture combinations. Report pilot-only capability at the same level, empirical and analytic final accuracy, orientation and counts. No finite criterion on policy-cost gains. Use 4000 paired bootstrap resamples within cell with equal weights between cells. All cells and errors remain. No stochastic training pilot.')
    configs=[(96,2,128,1.,True),(176,3,104,1.,True),(256,5,88,1.,True)]
    configs.extend((262144,k,1024,1.,False) for k in (2,3,5))
    configs.extend((4096,k,480,s,False) for k in (2,3,5) for s in (.60,1.,1.35))
    for j,(d,k,n,scale,raw) in enumerate(configs):
        f=law.specification(k);N=round(scale*law.budget(d,k,p['lam'],p['alpha']))
        a=round(k*N/(k+1));b=N-a;r=a//2
        assert b>0 and r>0
        alpha=np.array([a,r,a-r]);effective=alpha*d/(d-1+alpha)
        forecasts=[law.info(vals,b,d,f,p['lam']) for vals in ([a],[r,a-r])]
        for rec,vals in zip(forecasts,[effective[:1],effective[1:]]):
            rec['mean_energy']=law.info(vals,b,d,f,p['lam'])['approx']
        clk=law.clocks(k,p['lam'],tuple(p['levels']),max(p['horizons']),*p['rates']) if raw else None
        if raw:assert all(v[-1]<end for v,end in zip(clk['medians'],p['horizons']))
        c=dict(index=j,seed=516198211+100000*j,trainseed=13035014+100000*j,testseed=78190054+100000*j,
             d=d,k=k,n=n,scale=scale,full=raw,N=N,a=a,b=b,r=r,f=f,forecast=forecasts,clock=clk)
        p['cells'].append(c)
        print(j,d,k,n,N,a,b,'asymptotic',np.round([q['asymptotic'] for q in forecasts],4),'energy approximation',np.round([q['mean_energy'] for q in forecasts],4),flush=True)
    return p

def source_summary(X,Z):
    # No direction needed. For exact source labels z_i the inner product
    # of sum X_i z_i with the true unit vector is precisely sum z_i^2.
    v=Z@X;length=np.linalg.norm(v)
    return v/length,float(((Z@Z)/length)**2)
def teacher(c,i):
    rng=np.random.default_rng([c['seed'],i,305])
    z=rng.normal(size=(2,c['d']))
    return z/np.linalg.norm(z,axis=1)[:,None]
def active(c):
    return np.random.default_rng([c['seed'],490]).integers(0,2,c['n'])
def pilot_raw(c,i,lam,J):
    rng=np.random.default_rng([c['seed'],i,204])
    d=c['d'];a=c['a'];b=c['b'];h=c['r']
    w=teacher(c,i)
    A=rng.normal(size=(a,d));B=rng.normal(size=(a-h,d))
    y=A@w[0];g=B@w[1]
    summary=[source_summary(A,y),source_summary(A[:h],y[:h]),source_summary(B,g)]
    V=np.array([u[0] for u in summary]);R=np.array([u[1] for u in summary])
    x=rng.normal(size=(2,b,d))
    probs=.5+.5*lam*law.response(x[J]@w[J],c['f'])
    Y=np.where(rng.random(b)<probs,1,-1)
    proj=np.stack([x[0]@V[0],x[0]@V[1],x[1]@V[2]])
    return R,proj,Y
def pilot_reduced(c,i,n,lam,J):
    rng=np.random.default_rng([c['seed'],i,706])
    d=c['d'];a=c['a'];b=c['b'];h=c['r']
    # Conditional orthogonal part of a source sum has covariance energy times identity.
    t,u,v=[rng.chisquare(k,n) for k in [h,a-h,a-h]]
    L=np.sqrt(t*rng.chisquare(d-1,n))
    H=L+np.sqrt(u)*rng.normal(size=n)
    residual=H**2+u*rng.chisquare(d-2,n)
    overlap=H/np.sqrt(residual)
    R=np.stack([(t+u)**2/((t+u)**2+residual),t**2/(t*t+L*L),v/(v+rng.chisquare(d-1,n))],axis=1)
    Z0,Z1,M,E,N=rng.standard_normal(size=(5,n,b))
    G=overlap[:,None]*M+np.sqrt(1.-overlap[:,None]**2)*E
    Z=np.where(J[:,None]==0,Z0,Z1)
    Y=np.where(rng.random((n,b))<.5+.5*lam*law.response(Z,c['f']),1,-1)
    proj=np.sqrt(R[:,:,None])*np.stack([Z0,Z0,Z1],axis=1)+np.sqrt(1.-R[:,:,None])*np.stack([G,M,N],axis=1)
    return R,proj,Y

def public(c,p):
    L=p['lam'];tick=time.perf_counter();J=active(c)
    if c['full']:
        data=[pilot_raw(c,i,L,j) for i,j in enumerate(J)]
        R,P,Y=[np.stack(q) for q in zip(*data)]
        stats=statistics(c['f'],L,R,P,Y)
        out=dict(R=R,stats=stats,X=P,Y=Y.astype(np.int8))
    else:
        obs=[]
        for a in range(0,c['n'],24):
            n=min(24,c['n']-a)
            R,X,Y=pilot_reduced(c,a,n,L,J[a:a+n])
            obs.append((R,statistics(c['f'],L,R,X,Y)))
        R,V=[np.concatenate(q,axis=0) for q in zip(*obs)]
        out=dict(R=R,stats=V)
    assert out['stats'].shape==(c['n'],3) and np.isfinite(out['stats']).all()
    out['seconds']=time.perf_counter()-tick
    return out

def raw_file(c):return "summary%02d.npz"%c['index']
def future_file(j,i):return 'cell%d-%03d.npz'%(j,i)
def write_npz(f,x):
    with f.open('xb') as h:np.savez_compressed(h,**x)
def batches(p):
    for j,c in enumerate(p['cells']):
        if c['full']:
            for i in range(0,c['n'],4):yield j,i,min(4,c['n']-i)
def precheck(r):
    assert not (r/'receipt.json').exists()
    assert json.loads((r/'started.json').read_bytes())['forecast']==sha(r/'forecast.json')
def pilot(resume=False):
    if resume:r,p=trial(name),verify(name);precheck(r)
    else:r,p=begin(name)
    assert not (r/'pilot.json').exists()
    for c in p['cells']:
        dest=r/raw_file(c)
        if resume and dest.exists():
            audit_one(r,c,p,True);continue
        z=public(c,p);write_npz(dest,z)
        print('summary saved',c['index'],'seconds',round(float(z['seconds']),2),flush=True)
    save(r/'pilot.json',dict(utc=now(),files={raw_file(c):sha(r/raw_file(c)) for c in p['cells']}))
def issue():
    r,p=trial(name),verify(name);precheck(r)
    dig=json.loads((r/'pilot.json').read_bytes())['files']
    assert not (r/'issued.json').exists() and not (r/'forecast_sets.npz').exists()
    arrays={}
    for c in p['cells']:
        i=c['index'];f=raw_file(c)
        assert dig[f]==sha(r/f)
        with np.load(r/f) as data:
            z=data['stats']
            if c['full']:np.testing.assert_allclose(z,statistics(c['f'],p['lam'],data['R'],data['X'],data['Y']),atol=2.e-12)
            pick,prob,conf=choose(z)
        arrays[f'pick{i}']=pick;arrays[f'prob{i}']=prob;arrays[f'conf{i}']=conf
    write_npz(r/'forecast_sets.npz',arrays)
    save(r/'issued.json',dict(utc=now(),files={key:sha(r/key) for key in ['pilot.json','forecast.json','forecast_sets.npz']}))
    print('issued',sha(r/'issued.json'),flush=True)
def check_lock(r,p,require_cont=True):
    receipt=json.loads((r/'issued.json').read_bytes())
    pilot=json.loads((r/'pilot.json').read_bytes())
    assert list(sorted(pilot['files']))==sorted(raw_file(c) for c in p['cells'])
    assert set(receipt['files'])=={'pilot.json','forecast.json','forecast_sets.npz'}
    for f,h in {**receipt['files'],**pilot['files']}.items():assert sha(r/f)==h
    s=json.loads((r/'started.json').read_bytes())
    assert s['started']<=pilot['utc']<=receipt['utc']
    if require_cont:
        f=json.loads((r/'continued.json').read_bytes())
        assert f['lock']==sha(r/'issued.json') and receipt['utc']<=f['utc']
        if (r/'receipt.json').exists():assert f['utc']<=json.loads((r/'receipt.json').read_bytes())['finished']

def future_sample(p,c,i,n):
    d=c['d'];J=active(c)[i:i+n];theta=np.stack([teacher(c,u) for u in range(i,i+n)])
    M=p['checks'];T=[q*d for q in p['horizons']]
    args=[1,d,c['k'],n,i,c['trainseed'],c['testseed'],p['validation'],p['tests'],*T,M,
          *(np.array(p['rates'])/d),p['lam'],*c['f']['cuts'],*c['clock']['levels']]
    for j in range(n):args.extend([J[j],*theta[j].ravel()])
    z=subprocess.run(['work/choice'],text=True,capture_output=True,check=True,input=' '.join(map(str,args))+'\n')
    a=np.loadtxt(io.StringIO(z.stdout),ndmin=2)
    assert a.shape==(n,3+4*(6+M+1+2*d)) and np.isfinite(a).all()
    b=a[:,3:].reshape(n,2,2,-1)
    return dict(idx=a[:,0].astype(int),J=a[:,1].astype(int),eval_sec=a[:,2],theta=theta,seconds=b[:,:,:,0],
        valid=b[:,:,:,1].astype(int),test=b[:,:,:,2].astype(int),hit=b[:,:,:,3:6].astype(int),curve=b[:,:,:,6:7+M],
        init=b[:,:,:,7+M:7+M+d],weights=b[:,:,:,7+M+d:],seed=c['trainseed']+2*i)
def verify_batch(p,c,i,n,x):
    d=c['d']
    assert x['weights'].shape==(n,2,2,d) and int(x['seed'])==c['trainseed']+2*i
    np.testing.assert_array_equal(x['idx'],np.arange(i,i+n))
    np.testing.assert_array_equal(x['J'],active(c)[i:i+n])
    np.testing.assert_allclose(x['theta'],[teacher(c,u) for u in range(i,i+n)],atol=1.e-14)
    np.testing.assert_allclose(np.linalg.norm(x['weights'][:,:,1],axis=-1),1.,atol=1.e-13)
    assert np.all(x['init'][:,:,0]==0.)
    np.testing.assert_allclose(np.linalg.norm(x['init'][:,:,1],axis=-1),1.,atol=1.e-13)
    for j,q in [(0,'init'),(-1,'weights')]:
        z=np.einsum('nsad,nsd->nsa',x[q],x['theta'])
        np.testing.assert_allclose(x['curve'][:,:,:,j],z/np.maximum(np.linalg.norm(x[q],axis=3),1.e-30),atol=2.e-12)
    for key,k in [('valid','validation'),('test','tests')]:assert np.all((0<=x[key])&(x[key]<=p[k]))
    for j,m in enumerate(p['horizons']):
        S=m*d;grid=np.ceil(S*np.arange(p['checks']+1)/p['checks']).astype(int)
        h=x['hit'][:,:,j];assert np.all((h>=-1)&(h<=S))
        assert np.all(np.diff(np.where(h<0,S+1,h),axis=-1)>=0)
        q=x['curve'][:,:,j]
        if c['k']%2==0:q=abs(q)
        for l,z in enumerate(c['clock']['levels']):
            assert not np.any((q>=z)&(np.where(h[:,:,l,None]<0,S+1,h[:,:,l,None])>grid))
def future(resume=False):
    p=verify(name);r=trial(name);precheck(r);check_lock(r,p,resume)
    if not resume:
        assert not list(r.glob('cell*.npz'))
        save(r/'continued.json',dict(utc=now(),lock=sha(r/'issued.json')))
    for j,i,n in batches(p):
        f=r/future_file(j,i);c=p['cells'][j]
        if resume and f.exists():
            with np.load(f) as a:verify_batch(p,c,i,n,a)
            continue
        x=future_sample(p,c,i,n);verify_batch(p,c,i,n,x)
        write_npz(f,x)
        print('saved',j,i,'seconds',round(float(x['seconds'].sum()+x['eval_sec'].sum()),3),flush=True)
    check_lock(r,p);finish(name)
def loadcell(p,r,j):
    rows=[]
    for q,i,n in batches(p):
        if j!=q:continue
        with np.load(r/future_file(j,i)) as x:
            verify_batch(p,p['cells'][j],i,n,x)
            rows.append({k:x[k] for k in ['J','seconds','eval_sec','hit','curve','valid','test']})
    return {k:np.concatenate([s[k] for s in rows]) for k in rows[0]}
def audit_one(r,c,p,rebuild=False):
    with np.load(r/raw_file(c)) as x:
        assert x['stats'].shape==(c['n'],3)
        if rebuild:
            a=public(c,p)
            for k in [k for k in a if k!='seconds']:np.testing.assert_allclose(x[k],a[k],atol=2.e-10,rtol=2.e-10)
        if (r/'issued.json').exists():
            with np.load(r/'forecast_sets.npz') as u:
                for k,v in zip(['pick','prob','conf'],choose(x['stats'])):
                    np.testing.assert_allclose(u[k+str(c['index'])],v,atol=2.e-13)
def audit(rebuild=False):
    p=verify(name,True);r=trial(name);check_lock(r,p)
    for j,c in enumerate(p['cells']):
        audit_one(r,c,p,rebuild)
        if c['full']:loadcell(p,r,j)
    print('All pilot decisions, chronology and stored models checked. Regenerated public inputs',rebuild)
def ci(x):return dict(mean=x[0].tolist(),bounds=np.quantile(x[1:],[.025,.975],axis=0).tolist())
def finite(x):return float(x) if np.isfinite(x) else None
def score():
    p=verify(name,True);r=trial(name);check_lock(r,p)
    rng=np.random.default_rng(p['bootstrap']);rows=[]
    totals={'primary':[],'training':[]};policy=[];times=[];total_sec=np.zeros(3)
    updates=0;networks=0
    with np.load(r/'forecast_sets.npz') as issued:
        for j,c in enumerate(p['cells']):
            N=c['n'];d=c['d'];J=active(c);ix=np.arange(N)
            with np.load(r/raw_file(c)) as q:
                R=q['R'];total_sec[0]+=float(q['seconds'])
                pick,prob,conf=choose(q['stats'])
            for k,v in enumerate(['pick','prob','conf']):
                np.testing.assert_allclose(issued[v+str(j)],[pick,prob,conf][k],atol=2.e-13)
            correct=pick==J[:,None]
            err=(prob-(J==0)[:,None])**2
            # Best pilot summary for the concentrated design when source 1 is correct.
            # If source 2 is correct it has no source 2 row, so score a fair prediction.
            warm=.5+.5*p['lam']*law.curve(np.sqrt(R[:,0]),c['k'])*(J==0)
            obs=np.column_stack([correct,conf,err,correct[:,0].astype(float)-correct[:,1],
                  conf[:,0]-correct[:,0],warm,warm>=.70,prob[:,0]>=.5])
            idx=np.vstack([ix,rng.integers(0,N,(4000,N))]);a=obs[idx].mean(axis=1)
            row=dict(d=d,k=c['k'],scale=c['scale'],sets=N,N=c['N'],a=c['a'],b=c['b'],I=c['forecast'],
                     measurements=ci(a),truth_1=int(np.sum(J==0)),hits=correct.sum(axis=0).tolist())
            if not c['full']:
                if d==262144:totals['primary'].append(a)
                rows.append(row);continue
            totals['training'].append(a)
            z=loadcell(p,r,j);assert np.array_equal(z['J'],J)
            total_sec[1]+=float(z['seconds'].sum());total_sec[2]+=float(z['eval_sec'].sum())
            updates+=2*N*d*sum(p['horizons']);networks+=4*N
            ag=[];row['architecture']=[]
            for k,m in enumerate(p['horizons']):
                h=z['hit'][ix,J,k,:];ideal=c['clock']['medians'][k]
                records=[]
                for l,acc in enumerate(p['levels']):
                    t=np.where(h[:,l]<0,np.inf,h[:,l]/d)
                    records.append(dict(q=acc,median=finite(np.median(t)),predicted=ideal[l],hit=int(np.sum(t<np.inf))))
                observed=np.median(np.where(h[:,1]>=0,h[:,1]/d,np.inf))
                times.append(abs(observed/ideal[1]-1.))
                hit=correct&(h[:,1,None]>=0)
                q=z['curve'][ix,J,k,-1]
                end=.5+.5*p['lam']*law.curve(q,c['k'])
                risk=np.where(correct,end[:,None],.5)
                held=z['test'][:,:,k]/p['tests'];valid=z['valid'][:,:,k]/p['validation']
                v=held[ix,pick[:,0]];actual=held[ix,J]
                def fallback(decision,fee):
                    test=valid[ix,decision]
                    twice=test<p['validation_cut']
                    flip=(valid[ix,1-decision]>test)&twice
                    chosen=np.where(flip,1-decision,decision)
                    cost=(1.+twice)*m*d
                    views=cost+2*p['validation']+fee
                    return np.column_stack([held[ix,chosen],chosen==J,cost,views])
                b0=fallback(pick[:,0],c['a']+2*c['b'])
                b1=.5*(fallback(np.zeros(N,dtype=int),0)+fallback(np.ones(N,dtype=int),0))
                data=np.column_stack([hit,((hit-conf)**2),risk,v,actual,
                    ((end>=.70)&correct[:,0]),b0,b1,b0[:,0]-b1[:,0],(b0[:,3]-b1[:,3])/(m*d)])
                h0=data[idx].mean(axis=1);ag.append(h0)
                row['architecture'].append(dict(arch=p['arch'][k],events=records,policy=ci(h0),seconds=float(z['seconds'][:,:,k].sum())))
            policy.append(np.stack(ag,axis=1));rows.append(row)
    return dict(cells=rows,total_updates=updates,networks=networks,
      seconds=total_sec.tolist(),mean_timing_error=finite(np.mean(times)),primary=ci(np.mean(totals['primary'],axis=0)),
      full=ci(np.mean(totals['training'],axis=0)),outcomes=ci(np.mean(policy,axis=0)),
      columns='hit_concentrated hit_balanced prob_concentrated prob_balanced Brier_concentrated Brier_balanced gain confidence_gap initial_transfer initial_success choose_one'.split(),
      policy_columns='hit hit_bal brier brier_bal population population_bal fresh oracle_fresh end_hit validate_fresh validate_choice gradients views random_fresh random_choice gradients_random views_random test_gain delta_views_budget'.split())
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='freeze':freeze(name,plan(),sources)
    elif mode=='pilot':pilot()
    elif mode=='resume-pilot':pilot(True)
    elif mode=='issue':issue()
    elif mode=='future':future()
    elif mode=='resume':future(True)
    elif mode=='audit':audit(True)
    elif mode=='report':print(json.dumps(score(),indent=2,allow_nan=False))
    else:raise ValueError('freeze, pilot, issue, future, report or audit')
