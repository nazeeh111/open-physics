"""Prospective sign and timing test of the shared-activation variance mechanism."""
import csv,io,json,math,time,subprocess,sys
from pathlib import Path
import numpy as np
from varlaw import shape,Field,band,raw,gauss
from ledger import verify,trial,sha,freeze,begin,finish,save
name='40-variance'
sources=['src/variance.py','src/variance.cpp','src/varlaw.py']
def plan():
    p=dict(seed=46253171,validation=16358271,resample=551026,m=.25,tests=4096,boundary=band,
        shape=shape(),amplitude=.95,levels=[.1,.20,.35],tmax=8.,points=40,cells=[],
        role='Test the variance drift calculated for a shared smooth activation in the fixed-dimension step-to-zero limit. This is an independent conditional-variance task. It is not a simulation of the noiseless finite Hermite polynomial separation. No training rollout was used to choose these predictions. The common activation was selected by comparing population moments of smooth functions, including the angular rate at r=1 and transverse conditioning.',
        task='Y=1+epsilon sqrt(1 + delta sign(|Z|-median(|G|))) with independent fair epsilon. Each triple sees exactly the same entire sequence of labels and same irrelevant Gaussian coordinates and same latent sign. For delta=-.95 draw Z normal. For delta=+.95 redraw its magnitude from the opposite bin. For delta=0 draw an independent magnitude. Every marginal is Gaussian. Bayes mean is always one. The three networks start at the identical constant predictor on the cancellation family, with difference row radius one and cosine +.25 given by design. This is a seeded intervention, not an iid cold start. Training uses only each local (X,Y), one common scalar step, simultaneous gradients, no state manipulation. There is no prediction or feedback based on hidden overlap during training.',
        measurement='At 40 fixed times up to t=8 in units eta^2, compare the true scaled row difference to the hidden direction, radius and normal-coordinate norm. Positive squared overlap is agreement with a new pair rule, with exact probability by Gaussian angle and 4096 new pairs per triple for validation. Report final source excess over the irreducible risk 1 by Gaussian quadrature and mean signed label moments. First passage is the first of three consecutive recorded checks successful at R>=.20. Also include .10 and .35. No extrapolation for censored observations. Guards in the source count all nonfinite or out-of-range states as failures with zero later radius and cosine, zero pair score, no imputed source excess. Never rerun a bad replicate.',
        forecast='Numerically integrate the covariance and radius-cosine equations from the shared initial state. Angular sign in the large-d stationary-radius formula alone can be a poor baseline at small d. Predictions use the known setup and the step size; no learned calibration. Compare a no-motion forecast and the initial asymptotic angular slope extrapolated exponentially as a secondary baseline. Report every group and all negative controls. Time is wall time for the entire three-arm training including RNG.',
        hypotheses='The six primary cells average signed cosine and radius separately by arm at every check. Expect mean absolute error across these means <.10 on cosine and <.08 on radius, better cosine error than no motion and the initial large-d slope extrapolation. Expect the negative-Q channel to have higher mean final signed cosine than both controls in all four cells with d>=12, and the largest dimension to show larger paired final squared-overlap benefit than d=6 at both rates. Predict >.50 of negative-Q rows reach .20 sustained at d=24, <.25 do so in the positive-Q control at d>=12 pooled. Report all forecasts crossing times with eligibility, the d=6 exception, grouped uncertainty and cost. Secondary compare eta dependence, terminal transfer and final source excess.',
        interpretation='True signed and squared alignment and source risk are for evaluation. The paired test is transfer of the hidden variance direction. Perfect source mean does not itself imply any transfer. Statistical uncertainty intervals use 2000 matched resamples within each cell, with mean contrasts equally weighted across cells.')
    for j,(d,h,n) in enumerate([(6,.004,20),(12,.004,20),(24,.004,20),(6,.002,16),(12,.002,16),(24,.002,16)]):
        cap=int(round(p['tmax']/h**2));t=np.arange(1,1+p['points'])*cap//p['points']
        grid=t*h*h;forecasts=[]
        for a in (-p['amplitude'],p['amplitude'],0.):
            f=Field(d,p['shape'],a)
            rec=f.trace(p['m'],grid,p['levels'])
            rec['delta']=a;rec['asymptotic']=f.rate()
            control=Field(d,p['shape'],a,96).trace(p['m'],grid,p['levels'])
            rec['mesh_change']=float(np.max(abs(np.asarray(rec['path'])-control['path'])))
            rec['initial_slope']=(f(0,[1.,p['m']])[1]/p['m']).item()
            forecasts.append(rec)
        p['cells'].append(dict(d=d,step=h,reps=n,cap=cap,seed=p['seed']+j*10000,grid=grid.tolist(),
                               times=t.tolist(),forecasts=forecasts))
        print(d,h,n,cap,'ends',np.round([x['path'][-1] for x in forecasts],3).tolist(),
              'first',forecasts[0]['times'],flush=True)
    return p

def sample(c,p):
    q=p['shape'];d=c['d']
    args=[1,q['a'],q['b'],q['w'],q['c'],d,c['reps'],c['seed'],c['step'],p['m'],p['boundary'],
          p['amplitude'],c['cap'],p['points']]
    start=time.perf_counter()
    out=subprocess.run(['work/variance'],check=True,capture_output=True,text=True,input=' '.join(map(str,args))+'\n')
    elapsed=time.perf_counter()-start
    z=np.loadtxt(io.StringIO(out.stdout))
    assert z.shape==(3*c['reps'],5+p['points']*5+2*d+2) and np.isfinite(z).all()
    assert np.array_equal(z[:,:2],[[j,l] for j in range(c['reps']) for l in range(3)])
    assert (np.ptp(z[:,2:5].reshape(-1,3,3),axis=1)==0.).all()
    return z,elapsed

def excess(m,d,shape,n=64):
    a,b=m[:2];u=m[2:2+d];v=m[d+2:];s=math.sqrt(2.)
    r=np.linalg.norm(u);t=np.linalg.norm(v);j=u@v/(r*t)
    x,p=gauss(n)
    f=lambda z:shape['c']*raw(z,shape['b'])[0]
    y=j*x[:,None]+math.sqrt(max(0.,1.-j*j))*x[None,:]
    return ((a+b)/s-1)**2+.5*(p@((a*f(s*r*x[:,None])+b*f(s*t*y))**2)@p)
def align(m,d):
    w=(m[2:2+d]-m[d+2:])/math.sqrt(2.)
    return w/np.linalg.norm(w)
def confirm(curve,level):
    hit=(curve[:,:,2]**2>=level)&(curve[:,:,0]==0.)
    ok=hit[:,2:]&hit[:,1:-1]&hit[:,:-2]
    return np.where(ok.any(1),np.argmax(ok,1)+1,0)

def run():
    r,p=begin(name);times=[];rows=[];allmodels={}
    for i,c in enumerate(p['cells']):
        z,cost=sample(c,p)
        n=len(z);d=c['d'];t=5+p['points']*5
        curve=z[:,5:t].reshape(n,p['points'],5);m=z[:,t:];allmodels[str(i)]=m
        times.append(cost)
        hits=np.column_stack([confirm(curve,g) for g in p['levels']])
        for j in range(c['reps']):
            x=np.random.default_rng([p['validation'],i,j]).standard_normal((2*p['tests'],d))
            for arm in range(3):
                a=3*j+arm
                last=curve[a,-1]
                if last[0]==0.:
                    h=align(m[a],d)
                    assert abs(h[0]-last[2])<3.e-12
                    y=x@h
                    pair=float(np.mean((x[::2,0]*x[1::2,0]>=0)==(y[::2]*y[1::2]>=0)))
                    risk=float(excess(m[a],d,p['shape']))
                    change=abs(risk-float(excess(m[a],d,p['shape'],88)))
                else:pair=0.;risk=-1.;change=-1.
                rows.append([i,*z[a,:5],*last,*hits[a],pair,risk,change])
        with (r/f'cell_{i}.npz').open('xb') as f:np.savez_compressed(f,curve=curve,weights=m,meta=z[:,:5])
        print('trained',i,d,c['step'],c['reps'],round(cost,2),'s',flush=True)
    with (r/'models.npz').open('xb') as f:np.savez_compressed(f,**allmodels)
    with (r/'outcomes.csv').open('x') as f:
        v=csv.writer(f);v.writerow('cell rep arm y y2 naive fail r m normal meanpart hit10 hit20 hit35 pair source_excess sensitivity'.split());v.writerows(rows)
    save(r/'timing.json',times);finish(name)
def score():
    p=verify(name,True);r=trial(name)
    y=np.loadtxt(r/'outcomes.csv',delimiter=',',skiprows=1)
    rows=[];boot=[];errs=[];rng=np.random.default_rng(p['resample'])
    for i,c in enumerate(p['cells']):
        a=y[y[:,0]==i].reshape(-1,3,17)
        q=np.load(r/f'cell_{i}.npz')
        z=q['curve'].reshape(-1,3,p['points'],5)
        assert np.array_equal(z[:,:,-1],a[:,:,6:11])
        assert (np.ptp(a[:,:,3:6],axis=1)==0).all()
        expected=np.array([v['path'] for v in c['forecasts']])
        means=z[:,:,:,1:3].mean(axis=0);t=np.asarray(c['grid'])
        slope=np.array([v['asymptotic'] for v in c['forecasts']])
        baseline=np.minimum(1.,p['m']*np.exp(slope[:,None]*t))
        err=np.mean(abs(expected-means),axis=(0,1))
        e=[*err,float(np.mean(abs(means[:,:,1]-p['m']))),float(np.mean(abs(means[:,:,1]-baseline)))]
        errs.append(e)
        con=np.column_stack([a[:,0,8]-a[:,1,8],a[:,0,8]-a[:,2,8],a[:,0,8]**2-a[:,1,8]**2,
                             a[:,0,14]-a[:,1,14],a[:,0,14]-a[:,2,14]])
        res=con[rng.integers(0,len(con),(2000,len(con)))].mean(axis=1)
        boot.append(res)
        g=dict(d=c['d'],step=c['step'],rep=c['reps'],errors=list(map(float,e)),difference=con.mean(0).tolist(),
               interval=np.quantile(res,[.025,.975],axis=0).tolist(),arms=[])
        for j,v in enumerate(c['forecasts']):
            b=a[:,j,:];tms=[]
            for l,level in enumerate(p['levels']):
                ids=b[:,11+l].astype(int);obs=np.where(ids>0,t[np.maximum(0,ids-1)],np.inf)
                med=np.median(obs)
                tms.append(dict(g=level,pred=v['times'][l],hits=int(sum(ids>0)),median=float(med) if np.isfinite(med) else None))
            ok=b[:,15]>=0;truth=.5+2*(np.arcsin(np.clip(b[:,8],-1.,1.))/math.pi)**2
            g['arms'].append(dict(predicted=v['path'][-1],r=float(b[:,7].mean()),m=float(b[:,8].mean()),
                   R=float(np.mean(b[:,8]**2)),normal=float(np.median(b[:,9])),events=tms,failures=int(sum(b[:,6])),
                   pair=float(b[:,14].mean()),exact=float((truth*ok).mean()),forecast_pair=.5+2*(math.asin(v['path'][-1][1])/math.pi)**2,
                   exposure=float(b[:,15][ok].mean()) if ok.any() else None))
        rows.append(g)
    return dict(cells=rows,groups=len(y)//3,networks=len(y),updates=sum(3*v['reps']*v['cap'] for v in p['cells']),
            seconds=sum(json.load(open(r/'timing.json'))),stops=int(sum(y[:,6])),sensitivity=float(np.max(y[:,16])),
            max_forecast_grid_change=max(v['mesh_change'] for c in p['cells'] for v in c['forecasts']),
            errors=np.mean(errs,axis=0).tolist(),intervals=np.quantile(np.mean(boot,axis=0),[.025,.975],axis=0).tolist(),
            differences=np.mean([v['difference'] for v in rows],axis=0).tolist())
if __name__=='__main__':
    cmd=sys.argv[1]
    if cmd=='freeze':freeze(name,plan(),sources)
    elif cmd=='run':run()
    elif cmd=='report':print(json.dumps(score(),indent=2))
    else:raise ValueError('freeze, run or report')
