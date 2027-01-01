"""Matched comparison of complementary cycles, pair ordering, iid SGD and a rank-one estimator."""
import io,json,math,time,sys,subprocess
import numpy as np
from ledger import verify,sha,trial,freeze,begin,finish,save
from bufferlaw import p1,policy_parameters,median,steps,predicted,design
from orderlaw import codebook

name='45-buffer'
sources=['src/buffer.py','src/buffer.cpp','src/bufferlaw.py','src/orderlaw.py','src/affinelaw.py','src/affinefilter.py']

def init(c,rho):
    return np.random.default_rng(c['init']).normal(0.,rho/math.sqrt(c['d']),size=(c['reps'],2+2*c['d']))
def plan():
    p=dict(seed=52419603,init=826355,valid=8126026,tests=4096,boot=6001482,
        alpha=6.,power=1.,H=.17,rho=.5,code=codebook(),levels=[.20,.35,.5,.80],cells=[],
        arms=['cycles','pairs','unsorted','reverse cycles','rank-one estimator'],
        background='Buffer-size experiment after deriving the angular response of test 44. Parameters were chosen from the deterministic conditional group equations without a training pilot of the buffer. All initial states, examples and evaluation pairs are independent of previous trials. Tests are in the same coded environment as 44 with the same step coefficient. The known bit is decoded from the observed label only. Pre-pair and pre-buffer decisions never have access to the secret Gaussian coordinate.',
        method='Rotate to the sum and difference basis of two affine neurons, as in the previous raw trials. Each fresh buffer is shared in full by all five arms, with common initialization and identical labels. For cycles group by bit and epsilon times sign of the pre-buffer response difference. First half is sorted (0+,1+,0-,1-), second half (0-,1-,0+,1+), preserving arrival order within group. Reverse cycles flip the sign grouping on the 1 bit. The pairs arm applies trial 44 within each consecutive pair. All four use one fresh gradient per example, the same eta and identical architecture. The direct estimator starts with the same normalized row direction and updates v by adding 0.5/d times (B-Pr(B=1)) times dot(v,X) times X, then normalizing, a streaming eigenvector baseline using the same label decoder. It makes no prediction of source Y and is evaluated on pair transfer only.',
        metric='One check per complete buffer, including an initial check. Score .35 first squared-overlap crossing, and separately three consecutive successful checks. Report .20,.50,.80 as threshold controls, plus final sign agreement on 4096 new pairs for all arms and the corresponding exact angle score. Report failure counts and conditional source error averaged over the last ten valid recorded times per neural network, mean times for input generation and each strategy separately, and membership of every censored group. Timers include the decision, gradients and vector normalization where applicable. Model-probe costs, post-run validation and allocation outside the loop are excluded, with aggregate subprocess times separately. Arm evaluation order rotates. For cap-censored comparisons report restricted mean examples to the recorded event counting a miss as the full cap. That quantity is not an extrapolated time to success. Bootstrap 4000 matched resamples within dimension and weight dimensions equally. A guard means subsequent zero coordinates and zero transfer, no extrapolation.',
        predictions='Primary forecast of the cell median from the frozen eight-segment ODE, evaluated at a Gaussian median absolute initial cosine with the corresponding starting radius and limiting other coordinates. Include .35 and all secondary levels with two substep meshes, the asymptotic clock and the separate initial-angle plug-in. The ODE ignores deviations of counts and states from conditional means, within-segment finite sample terms and random future timing. No calibration. Expect a finite .35 median in all dimensions with mean absolute relative error to the ODE below .40. Forward cycles should reach .35 sustained in over .65 of the runs and each neural control in under .25 averaged across dimensions. Final pair gain over pair and unsorted SGD each above .08, source risk change versus unsorted below .12 in magnitude, and restricted mean samples to first .35 below 65 percent of the pair arm. Report the stronger rank-one baseline regardless, predicted faster at .35. Time forecasts for probes are distinct from the label-only intervention that changes the order. No architecture-independent superiority claimed.')
    z=policy_parameters(p['H'],p['code']);p['law']=z;p['direct']=.5;p['p1']=float(p1)
    for k,(d,n,cap) in enumerate([(48,40,94),(80,36,120),(160,24,158),(320,16,200)]):
        B,delta,m=design(d,z,p['code'],p['rho'],p['alpha'],p['power'],p['levels'],cap,2)
        _,_,f=design(d,z,p['code'],p['rho'],p['alpha'],p['power'],p['levels'],cap,4)
        c=dict(d=d,reps=n,seed=p['seed']+k*2000,init=p['init']+k,B=B,delta=delta,t=cap,eta=z['c']/d,
               prior=median(d,delta,z,p['levels']),ode=m,fine=f['hits'],
               stepchange=float(np.max(abs(np.asarray(m['path'])-f['path']))))
        w=init(c,p['rho'])[:,2+d:];m0=w[:,0]/np.linalg.norm(w,axis=1)
        c['initial']=m0.tolist()
        c['point']=[np.maximum(0.,predicted(d,delta,z,m0[i],p['levels'])).tolist() for i in range(n)]
        p['cells'].append(c)
        print(d,n,B,delta,cap,m['hits'],np.round(c['prior'],2),c['stepchange'],flush=True)
    return p
def jobs(p):
    for k,c in enumerate(p['cells']):
        for i in range(0,c['reps'],4):yield k,i,min(4,c['reps']-i)
def filename(k,i):return f'cell{k}-{i:03d}.npz'
def sample(c,k,i,n,p):
    d=c['d'];v=init(c,p['rho'])[i:i+n]
    h=p['code'];T=c['t']
    args=[1,h['count'],h['scale'],h['span'],d,i,n,c['B'],T,c['seed'],c['eta'],p['direct']/d,p['p1'],*v.ravel()]
    t=time.perf_counter()
    o=subprocess.run(['work/buffer'],text=True,input=' '.join(map(str,args))+'\n',capture_output=True,check=True)
    cost=time.perf_counter()-t
    z=np.loadtxt(io.StringIO(o.stdout),ndmin=2)
    assert z.shape==(n,1+T*29+4*(2*d+2)+d+6) and np.isfinite(z).all()
    assert np.array_equal(z[:,0],np.arange(i,i+n))
    end=1+T*29
    h=z[:,1:end].reshape(n,T,29);curve=h[:,:,:-1].reshape(n,T,4,7).transpose(0,2,1,3)
    wt=z[:,end:-6-d].reshape(n,4,2+2*d)
    direct=z[:,-6-d:-6]
    pair=validate(c,k,i,n,p,curve,h[:,:,-1],wt,direct)
    return dict(curve=curve,weights=wt,direct=direct,alignment=h[:,:,-1],pair=pair,elapsed=cost,timers=z[:,-6:],seed=c['seed']+i)
def validate(c,k,i,n,p,h,m,wt,direct):
    d=c['d'];a=np.zeros((n,5))
    for j,row in enumerate(wt):
        x=np.random.default_rng([p['valid'],k,i+j]).standard_normal((2*p['tests'],d))
        truth=x[::2,0]*x[1::2,0]>=0.
        def pair(w):
            y=x@w
            return np.mean((y[::2]*y[1::2]>=0)==truth)
        for l,v in enumerate(row):
            if h[j,l,-1,0]:continue
            w=v[d+2:];u=v[2:2+d];vec=v[0]*u+v[1]*w
            assert abs(w[0]/np.linalg.norm(w)-h[j,l,-1,1])<3.e-12
            assert abs(1.+(v[0]-1.)**2+vec@vec-h[j,l,-1,4])<3.e-12
            a[j,l]=pair(w)
        q=direct[j]
        assert abs(np.linalg.norm(q)-1.)<3.e-12 and abs(q[0]-m[j,-1])<3.e-12
        a[j,4]=pair(q)
    return a
def run(resume=False):
    if not resume:r,p=begin(name)
    else:
        p=verify(name);r=trial(name)
        assert not (r/'receipt.json').exists()
        assert json.loads((r/'started.json').read_bytes())['forecast']==sha(r/'forecast.json')
    for k,i,n in jobs(p):
        path=r/filename(k,i);c=p['cells'][k]
        if resume and path.exists():
            with np.load(path) as v:
                assert int(v['seed'])==c['seed']+i and v['curve'].shape==(n,4,c['t'],7)
                assert np.array_equal(v['pair'],validate(c,k,i,n,p,v['curve'],v['alignment'],v['weights'],v['direct']))
            continue
        out=sample(c,k,i,n,p)
        with path.open('xb') as f:np.savez_compressed(f,**out)
        print('saved',k,i,'cost',round(out['elapsed'],3),'guards',int(out['curve'][:,:,-1,0].sum()),flush=True)
    finish(name)
def loadcell(p,r,k,revalidate=False):
    c=p['cells'][k];v=[];cost=0.
    for cell,j,n in jobs(p):
        if k!=cell:continue
        with np.load(r/filename(k,j)) as z:
            assert int(z['seed'])==c['seed']+j and z['curve'].shape==(n,4,c['t'],7)
            if revalidate:
                np.testing.assert_array_equal(z['pair'],validate(c,k,j,n,p,z['curve'],z['alignment'],z['weights'],z['direct']))
            v.append([z[t] for t in ['curve','alignment','pair','timers']]);cost+=float(z['elapsed'])
    hist,m,pair,times=(np.concatenate(a,axis=0) for a in zip(*v))
    return hist,np.concatenate([hist[:,:,:,1],m[:,None,:]],axis=1),pair,times,cost
def first(a,t,sustained=False):
    h=a>=t
    if sustained:h=h[:,:,:-2]&h[:,:,1:-1]&h[:,:,2:]
    return np.where(h.any(2),np.argmax(h,2),np.inf)
def finite(x):return float(x) if np.isfinite(x) else None
def interval(q):return dict(point=q[0].tolist(),ci=np.quantile(q[1:],[.025,.975],axis=0).tolist())
def score():
    p=verify(name,True);r=trial(name)
    records=[];cl=[];times=[];elapsed=0.;tot=0;rm=[];errors=[];guards=0
    rng=np.random.default_rng(p['boot'])
    for k,c in enumerate(p['cells']):
        d=c['d'];n=c['reps'];T=c['t'];B=c['B']
        v,m,pair,cost,secs=loadcell(p,r,k)
        elapsed+=secs;times.append(cost.sum(0));tot+=n*B*T
        x=m*m
        initial=np.tile(np.array(c['initial'])[:,None,None],(1,5,1))**2
        x=np.concatenate([initial,x],axis=2)
        fail=v[:,:,-1,0];guards+=int(np.sum(fail))
        valid=v[:,:,-10:,0]==0
        risk=(v[:,:,-10:,4]*valid).sum(2)/np.maximum(valid.sum(2),1)
        rec=dict(d=d,n=n,B=B,blocks=T,eta=c['eta'],mesh=c['stepchange'],timers=cost.sum(0).tolist(),
            per_arm_updates=n*B*T,mean_risk=risk.mean(0).tolist(),stops=fail.sum(0).astype(int).tolist(),
            pair=pair.mean(0).tolist(),R=x[:,:,-1].mean(0).tolist(),
            exact=((.5+2.*(np.arcsin(np.clip(m[:,:,-1],-1.,1.))/np.pi)**2)*np.column_stack([1.-fail,np.ones(n)])).mean(0).tolist(),events=[])
        for j,t in enumerate(p['levels']):
            f=first(x,t);g=first(x,t,True);med=np.median(f,axis=0)
            rec['events'].append(dict(level=t,hits=np.isfinite(f).sum(0).tolist(),sustained=np.isfinite(g).sum(0).tolist(),
              median=list(map(finite,med)),median3=list(map(finite,np.median(g,axis=0))),restricted=np.minimum(f,T).mean(0).tolist(),
              ode=c['ode']['hits'][j],clock=c['prior'][j],conditional_mae=float(np.mean(abs(np.minimum(f[:,0],T)-np.minimum(np.array(c['point'])[:,j],T)))),
              fixed_mae=float(np.mean(abs(np.minimum(f[:,0],T)-min(c['prior'][j],T))))))
            if j==1:
                assert c['ode']['hits'][j] is not None
                errors.append(finite(abs(med[0]/c['ode']['hits'][j]-1.)))
                rec['primary_sgd_to_pair']=float(np.minimum(f[:,0],T).mean()/np.minimum(f[:,1],T).mean())
                v1=np.column_stack([np.isfinite(g),pair[:,0]-pair[:,1],pair[:,0]-pair[:,2],pair[:,0]-pair[:,4],risk[:,0]-risk[:,2],
                    np.minimum(f,T)/T,np.isfinite(f)])
                idx=np.vstack([np.arange(n),rng.integers(0,n,(4000,n))])
                vals=v1[idx].mean(1);cl.append(vals)
                rm.append(vals[:,9]/np.maximum(1.e-8,vals[:,10]))
        records.append(rec)
    z=np.mean(cl,axis=0)
    return dict(cells=records,arms=p['arms'],replicates=sum(c['reps'] for c in p['cells']),sgd_models=4*sum(c['reps'] for c in p['cells']),
           shared_examples=tot,sgd_updates=4*tot,spectral_updates=tot,subprocess_seconds=elapsed,stops=guards,
           costs=np.sum(times,axis=0).tolist(),
           metrics='sustained_cycle sustained_pair sustained_plain sustained_reverse sustained_direct gain_pair gain_plain gain_direct risk_delta cycle_time pair_time plain_time reverse_time direct_time hit_cycle hit_pair hit_plain hit_reverse hit_direct restricted_ratio'.split(),
           stats=interval(np.column_stack([z,np.mean(rm,axis=0)])),median_error=float(np.mean(errors)) if None not in errors else None)
if __name__=='__main__':
    cmd=sys.argv[1]
    if cmd=='freeze':freeze(name,plan(),sources)
    elif cmd in ('run','resume'):run(cmd=='resume')
    elif cmd=='report':print(json.dumps(score(),indent=2))
    else:raise ValueError('freeze, run, resume or report')
