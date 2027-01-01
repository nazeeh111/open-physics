"""A permutation of four conditionally anisotropic groups. Shared raw data at d<=256."""
from pathlib import Path
import io,json,sys,subprocess,math
import numpy as np
import relaylaw as law
from ledger import begin,sha,trial,verify,freeze,finish

name='49-relay'
sources=['src/relay.py','src/relaylaw.py','src/relay.cpp']

def plan():
    p=law.constants()
    p.update(seed=5371290,init=96147082,validate=2128891,tests=8192,resample=471709,levels=[.1,.25,.4],
             arms=['ordered','perpendicular switch','arrival','zero tilt','shrinking tilt'],cells=[],
        design='One unit row with output P^2/2. Normalized square-loss gradient with eta=.19/d. Stream length is a multiple of d fixed by a .75 first-passage forecast at squared hidden-plane overlap .25. No trajectory pilot. All arms use the same starting row, sign, amplitude, bin assignment and sample count per set. The two family axes meet at angle beta. Each family has two orthogonal preferred axes. Assign classes from labels only by digit sum modulo four of the recovered integer, then exchange the low bit for negative residuals. Use stable grouping in order 0,2,1,3. The first three arms share beta=asin(1/sqrt(3)), the maximizer of cos^2(beta)*sin(beta) in (0,pi/2). Change the order to 0,1,2,3 or keep arrival. The last two arms rotate the second family to angles zero and d^(-.25), respectively, holding labels fixed.',
        computation='In dimensions 128 and 256 retain all d coordinates and weights. The first three arms use the identical input vectors, and the last two use a rigid rotation of only the second family within the hidden plane. For the three larger cells share two initial coordinates, the base pair of Gaussian coordinates per example and independent normal and chi-square innovations across moving row frames. This coupling gives each arm its exact overlap law but is not a common full input matrix. Each step uses a new sample once. All N labels are available for sorting. Full-buffer cost includes all N. Store the overlap curve every d updates, switches and first events at update resolution. Guards invalidate the complete arm and count as misses. Runtime includes generating inputs and updates and excludes independent transfer evaluations.',
        criterion='Primary first passage at squared radius .25. Secondary levels .10 and .40. Record first passage and final exceedance separately. Average incidence, scores and gains with equal weights across dimensions within each regime. Use 4000 paired bootstrap draws independently within dimension. Censored times are infinite. For the ordered and shrinking arms, forecast first passage using accumulated gain, the product of three boundary cosines and first-stage equilibrium seeding, followed by the nonlinear reciprocal-drift integral. Score Brier on the full grid, extension of the terminal-stage CDF to earlier times is heuristic. Compare with an ablation dropping all projection costs, plus a never forecast. Compute transfer at terminal time as agreement of absolute projections on two independent Gaussian inputs ranked by the trained row and a unit target normal to the second family axis within the hidden plane. No probe fit. Evaluate both exact population agreement and independent Gaussian pairs for full weights. The target rotates in the last two arms.',
        hypotheses='Primary tests on marginal paths at d=1024,4096,16384. At level .25 the ordered-arm mean incidence should lie within .12 of .75, mean absolute relative error for unconditional median time below .18. Mean incidence for shrinking tilt should be within .15 of its predicted mean. Both geometry-based CDFs should have lower mean Brier than omitting projection factors. Ordered incidence should beat each perpendicular-switch, arrival and zero-tilt control by at least .25 on average. Expect final transfer for ordered above arrival. Smaller shared-vector cells are a separate stress test with the directional predictions of higher incidence and terminal transfer versus arrival. Report every failed comparison. The asymptotic claim concerns specified geometries and a population stopping criterion. No optimality claim over all control laws for finite d.')
    for j,(d,n,raw) in enumerate([(128,40,True),(256,32,True),(1024,112,False),(4096,96,False),(16384,56,False)]):
        N=law.size(d,p,.25,.75)
        assert N*(d if raw else 4)<=18000000
        b=p['optimal'];sm=d**(-.25)
        pred=[[law.predict(d,N,t,v,p) for v in p['levels']] for t in (b,sm)]
        c=dict(d=d,T=N,raw=raw,reps=n,init=p['init']+j,seed=p['seed']+j*3000,eta=p['c']/d,beta=[b,b,b,0.,sm],forecast=pred)
        p['cells'].append(c)
        print(d,N,n,raw,[(round(g[1]['prob'],6),round(g[1]['clock'],4)) for g in pred],flush=True)
    return p

def start(c,i,n):
    v=np.array([np.random.default_rng([c['init'],j]).standard_normal(c['d']) for j in range(i,i+n)])
    return v/np.linalg.norm(v,axis=1)[:,None]
def jobs(p):
    for j,c in enumerate(p['cells']):
        for i in range(0,c['reps'],4):yield j,i,min(4,c['reps']-i)
def path(j,i):return f'cell{j}-{i:03d}.npz'
def axis(c):
    b=np.array(c['beta'])
    return np.array([-np.sin(b),np.cos(b)])
def validate(p,c,i,w):
    target=axis(c)
    a=[]
    for j,m in enumerate(w):
        x=np.random.default_rng([p['validate'],c['d'],j+i]).standard_normal((2,p['tests'],c['d']))
        s=np.abs(x@m.T);q=np.abs(x[:,:,:2]@target)
        a.append(np.mean((s[0]>s[1])==(q[0]>q[1]),axis=0))
    return np.array(a)
def sample(p,c,i,n):
    r=int(c['raw']);d=c['d'];N=c['T'];m=N//d;v=start(c,i,n);q=p['channel']
    params=[1,q['span'],q['scale'],d,N,r,n,i,c['seed'],c['beta'][0],c['beta'][4],c['eta'],*v.ravel()]
    a=subprocess.run(['work/relay'],check=True,capture_output=True,text=True,input=' '.join(map(str,params))+'\n')
    x=np.loadtxt(io.StringIO(a.stdout),ndmin=2)
    assert x.shape==(n,6+5*(2*m+12+d*r)) and np.isfinite(x).all()
    k=2*m;z=x[:,5:-1].reshape(n,5,-1);w=z[:,:,k+12:]
    return dict(meta=x[:,:5].astype(int),curves=z[:,:,:k].reshape(n,5,m,2),boundary=z[:,:,k:k+8].reshape(n,5,4,2),
        bad=z[:,:,k+8].astype(int),hit=z[:,:,k+9:k+12].astype(int),weights=w,seconds=x[:,-1],seed=c['seed']+i,
        initial=v if r else v[:,:2],agreement=validate(p,c,i,w) if r else np.empty((n,0)))
def check(p,c,i,n,z,extra=False):
    raw=c['raw'];N=c['T'];d=c['d']
    assert z['curves'].shape==(n,5,N//d,2) and int(z['seed'])==i+c['seed']
    assert z['hit'].shape==(n,5,3)
    np.testing.assert_array_equal(z['meta'][:,0],np.arange(i,i+n))
    np.testing.assert_array_equal(np.sum(z['meta'][:,1:],axis=1),N)
    assert np.all((z['hit']>=-1)&(z['hit']<=N))
    assert np.all(np.sum(z['curves']**2,axis=-1)<=1.+2.e-10)
    np.testing.assert_allclose(z['curves'][:,:,-1],z['boundary'][:,:,-1],atol=2.e-12)
    r=np.sum(z['curves']**2,axis=-1)
    for k,t in enumerate(p['levels']):
        t0=np.where(z['hit'][:,:,k]<0,np.inf,z['hit'][:,:,k])
        assert not np.any((r>=t)&(t0[:,:,None]>np.arange(d,N+1,d)))
    assert z['weights'].shape==(n,5,d if raw else 0)
    if raw:
        np.testing.assert_allclose(np.linalg.norm(z['weights'],axis=2),1.-z['bad'],atol=2.e-12)
        np.testing.assert_allclose(z['weights'][:,:,:2],z['curves'][:,:,-1],atol=2.e-12)
        if extra:np.testing.assert_allclose(z['agreement'],validate(p,c,i,z['weights']),atol=1.e-12)
    v=start(c,i,n)
    np.testing.assert_allclose(z['initial'],v if raw else v[:,:2],atol=1.e-12)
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
        with f.open('xb') as a:np.savez_compressed(a,**z)
        print('saved',j,i,'seconds',round(sum(z['seconds']),2),'guards',int(z['bad'].sum()),flush=True)
    finish(name)
def loadcell(p,r,j,extra=False):
    rows=[];c=p['cells'][j]
    for b,i,n in jobs(p):
        if b!=j:continue
        with np.load(r/path(j,i)) as a:
            check(p,c,i,n,a,extra)
            rows.append({t:a[t] for t in ['curves','hit','seconds','meta','boundary','bad','agreement']})
    return {t:np.concatenate([q[t] for q in rows]) for t in rows[0]}
def iq(x):return dict(estimate=x[0].tolist(),ci=np.quantile(x[1:],[.025,.975],axis=0).tolist())
def finite(t):return float(t) if math.isfinite(t) else None
def score():
    p=verify(name,True);r=trial(name);rng=np.random.default_rng(p['resample'])
    rows=[];groups={True:[],False:[]};totals={True:0,False:0};elapsed=0.;guards=0
    for j,c in enumerate(p['cells']):
        x=loadcell(p,r,j);d=c['d'];T=c['T'];n=c['reps'];raw=c['raw']
        elapsed+=float(x['seconds'].sum());guards+=int(x['bad'].sum());totals[raw]+=5*T*n
        h=np.where((x['hit']>=0)&(x['bad'][:,:,None]==0),x['hit'],np.inf)
        m=x['curves'][:,:,-1];rad=np.sum(m**2,axis=2)
        v=np.sum(m*axis(c).T[None,:,:],axis=2)
        transfer=.5+2.*(np.arcsin(np.minimum(np.abs(v),1.))/np.pi)**2
        events=[]
        for k,t in enumerate(p['levels']):
            events.append(dict(level=t,hits=np.isfinite(h[:,:,k]).sum(axis=0).tolist(),
               end=np.sum((rad>=t)&(x['bad']==0),axis=0).tolist(),median=[finite(t0) for t0 in np.median(h[:,:,k]/d,axis=0)],
               predicted=[z[k]['prob'] for z in c['forecast']],median_prediction=[z[k]['clock'] for z in c['forecast']]))
        a=h[:,:,1];first=np.isfinite(a).astype(float);end=((rad>=.25)&(x['bad']==0)).astype(float)
        grid=np.arange(1,T//d+1)
        data=[first,end,transfer]
        for k in [1,2,3,4]:
            data.append(first[:,0]-first[:,k])
        data.append(transfer[:,0]-transfer[:,2])
        for k,arm in enumerate([0,4]):
            obs=a[:,arm,None]/d<=grid
            z=c['forecast'][k][1]
            scores=[np.mean((obs-b)**2,axis=1) for b in [z['trajectory'],z['zero'],np.zeros(len(grid))]]
            data.extend([*scores,scores[0]-scores[1],scores[0]-scores[2]])
        data.append(first[:,0]-end[:,0])
        idx=np.vstack([np.arange(n),rng.integers(0,n,(4000,n))]);s=np.column_stack(data)[idx].mean(axis=1)
        groups[raw].append(s)
        ends=np.cumsum(x['meta'][:,[1,3,2,4]],axis=1)
        rows.append(dict(d=d,T=T,n=n,raw=raw,events=events,metrics=iq(s),seconds=float(x['seconds'].sum()),
                    transfer=x['agreement'].mean(0).tolist() if raw else None,
                    early=[int((a[:,arm]<=ends[:,2]).sum()) for arm in [0,4]],
                    switches=np.mean(np.sum(x['boundary']**2,axis=-1),axis=0).tolist()))
    def summary(raw):
        a=[v for v in rows if v['raw']==raw]
        q=[v['events'][1] for v in a]
        err=[abs(t['median'][0]/t['median_prediction'][0]-1.) if t['median'][0] is not None else np.inf for t in q]
        return dict(metrics=iq(np.mean(groups[raw],axis=0)),updates=totals[raw],runs=5*sum(v['n'] for v in a),
            predicted=np.mean([t['predicted'] for t in q],axis=0).tolist(),median_error=finite(np.mean(err)))
    names=[k+'_'+w for k in ['first','final','transfer'] for w in ['order','perp','arrival','zero','small']]
    names+='gain_perp gain_arrival gain_zero gain_small transfer_gain'.split()
    names+=[k+'_'+w for k in ['order','small'] for w in ['brier','omit','never','delta_omit','delta_never']]
    names.append('relapse')
    assert len(names)==len(groups[True][0][0])
    return dict(cells=rows,full=summary(True),reduced=summary(False),total=sum(totals.values()),seconds=elapsed,stops=guards,names=names)
if __name__=='__main__':
    cmd=sys.argv[1]
    if cmd=='freeze':freeze(name,plan(),sources)
    elif cmd in ('run','resume'):run(cmd=='resume')
    elif cmd=='report':print(json.dumps(score(),indent=2))
    else:raise ValueError('freeze, run, resume or report')
