"""A separate, prospective test of the angular diffusion law after experiment 40."""
import csv,json,math,time,sys
from pathlib import Path
import numpy as np
import variance as rawtest
from ledger import verify,trial,sha,freeze,begin,finish,save
from varlaw import Field,band,shape
from angular import solve,tables
name='41-rotation'
sources=rawtest.sources+['src/rotation.py','src/angular.py']
def plan():
    p=dict(seed=59234111,validation=8300962,resample=892337,m=.25,tests=4096,boundary=band,
        shape=shape(),amplitude=.95,levels=[.1,.20,.35],tmax=5.625,points=50,cells=[],
        role='Independent predictions after the failed mean-ODE test in experiment 40. The tangent covariance and curvature correction were derived and checked exploratorily on experiment 40, including its rates and dimensions. No outcomes from 41 are used to specify or adjust the predictions. A new master seed, validation stream, three new dimensions, two new step sizes and a shorter horizon are used. This is a seeded, constant-mean test of the variance term, not a cold start on the high-order polynomial.',
        task='As in trial 40. The latent Gaussian input sign, irrelevant coordinates and all Y labels are held fixed within each triple. Change the association of the observed teacher magnitude to the noise amplitude from negative to positive to independent, preserving the marginal Gaussian input and marginal label laws. The initial difference row has radius 1 and prescribed signed cosine .25. Train two hidden neurons on fresh single examples with the same step size for all parameters. For each d the two step sizes share the same initialization, label and input stream up to the first budget. Disjoint seeds across d.',
        measurement='As in trial 40, with 50 equally spaced checks ending at 5.625 on the step-squared clock. A level is confirmed only when reached at three consecutive checks. Score the event of having confirmed by each check, including the final check, so confirmation time is two checks after the recorded first index. No censor extrapolation. An invalid training state gets zero coordinates and pair score thereafter and cannot trigger any later confirmation. Pair agreement uses 4096 independent validation pairs per triple. Source excess by Gaussian quadrature. The equal-compute secondary comparison uses the eighth slow check versus the fiftieth fast check at exactly 400000 examples.',
        forecast='Use the exact tangent fluctuation covariance from the Sylvester correction. Propagate a one-dimensional diffusion on the signed cosine with deterministic radius driven at zero cosine separately by channel. Keep the Ito curvature and mixed radial-tangent terms and the original drift. This is a finite-step approximation. Compare the original deterministic ODE, no motion, and a diffusion-only control dropping just the angular covariance drift from the ODE, retaining curvature and all noise anisotropy. Primary grid has 160 intervals per unit, 96 Gaussian nodes, 16 radius intervals and implicit time steps at most .012. Also compute an independent finer mesh on the negative channel in every cell. None of the performance comparisons may select a mesh using outcomes.',
        hypotheses='Primary equally weighted cell, arm and check MAE on the empirical mean signed cosine below .075 and lower than ODE and no motion. Integrated Brier score of the .20 confirmed event lower than ODE and no motion. Report other levels regardless. Secondary compare to diffusion-only on mean signed cosine, squared cosine and Brier, terminal squared overlap and validation transfer for every arm, interval coverage, sign of the effect of a smaller step in the negative channel, and equal-update results. In the largest dimension the negative channel should have lower terminal signed cosine at the larger step. The positive channel should have higher pooled confirmation frequency than the negative channel at the larger step. Report failures and compute. Uncertainty uses 4000 matched bootstrap draws within dimension conserving both steps and all channels, equal weight per cell. Levels are exploratory apart from .20.',
        grid=dict(nx=160,nq=96,nr=16,hmax=.012),fine=dict(nx=256,nq=128,nr=24,hmax=.006))
    for j,d in enumerate((10,16,26)):
        recs=[]
        for h in (.00375,.0015):
            cap=int(round(p['tmax']/h**2));t=np.arange(1,1+p['points'])*cap//p['points']
            recs.append(dict(d=d,step=h,reps=30,cap=cap,seed=p['seed']+j*10000,
                          grid=(t*h*h).tolist(),times=t.tolist(),forecasts=[]))
        assert recs[0]['times'][-1]==recs[1]['times'][7]==400000
        for delta in (-p['amplitude'],p['amplitude'],0.):
            mesh=tables(d,p['shape'],delta,160,96,16)
            fine=tables(d,p['shape'],delta,256,128,24) if delta<0 else None
            for c in recs:
                args=[d,p['shape'],delta,c['step'],p['m'],c['grid'],p['levels']]
                v=Field(d,p['shape'],delta)
                b=v.trace(p['m'],np.array(c['grid']),p['levels'])
                b['asymptotic']=v.rate();b['delta']=delta
                b['full']=solve(*args,mesh=mesh,**p['grid'])
                b['noise']=solve(*args,mesh=mesh,mode='noise',**p['grid'])
                if fine is not None:
                    q=solve(*args,mesh=fine,**p['fine'])
                    b['sensitivity']={k:float(np.max(abs(np.asarray(q[k])-b['full'][k]))) for k in ('path','hit')}
                b['mesh_change']=b.get('sensitivity',{}).get('path',0.)
                c['forecasts'].append(b)
                print(d,c['step'],delta,'means',np.round(b['full']['path'][-1],4),'confirmed',np.round(b['full']['hit'][-1],4),
                      'sensitivity',b.get('sensitivity'),flush=True)
        p['cells'].extend(recs)
    return p

def run():
    previous=rawtest.name
    rawtest.name=name
    try:rawtest.run()
    finally:rawtest.name=previous

def deterministic(c,m,levels):
    det=np.array([f['path'] for f in c['forecasts']])
    base=det.copy();base[:,:,0]=1.;base[:,:,1]=m
    def convert(a):
        test=a[:,:,1,None]**2>=np.array(levels)
        ok=test[:,2:]&test[:,1:-1]&test[:,:-2]
        hit=np.pad(np.maximum.accumulate(ok,axis=1),((0,0),(2,0),(0,0)))
        return np.dstack([a,a[:,:,1]**2,.5+2*(np.arcsin(a[:,:,1])/math.pi)**2]),hit.astype(float)
    return convert(det),convert(base)

def score():
    p=verify(name,True);r=trial(name)
    y=np.loadtxt(r/'outcomes.csv',delimiter=',',skiprows=1)
    methods=['full','noise','ODE','still']
    metrics=['m','R','r','pair','B10','B20','B35','finalB20','mse','Rfinal']
    rng=np.random.default_rng(p['resample'])
    groups=[];samples=[];pairs=[];out=[];observations=[];margins=[];idx=None
    for i,c in enumerate(p['cells']):
        b=c['forecasts'];a=y[y[:,0]==i].reshape(c['reps'],3,-1)
        v=np.load(r/f'cell_{i}.npz')['curve'].reshape(-1,3,p['points'],5)
        assert np.array_equal(v[:,:,-1,:],a[:,:,6:11]) and (np.ptp(a[:,:,3:6],axis=1)==0).all()
        m=v[:,:,:,2];R=m*m;radius=v[:,:,:,1]
        g=np.arange(1,p['points']+1)
        ids=a[:,:,11:14].astype(int)[:,:,None,:]
        event=((ids>0)&(ids+2<=g[None,None,:,None])).astype(float)
        for j,level in enumerate(p['levels']):
            q=(R>=level)&(v[:,:,:,0]==0)
            np.testing.assert_array_equal(event[:,:,2:,j],np.maximum.accumulate(q[:,:,:-2]&q[:,:,1:-1]&q[:,:,2:],axis=2))
        if i%2==0:idx=np.vstack([np.arange(len(v)),rng.integers(0,len(v),(4000,len(v)))])
        assert idx is not None and idx.shape[1]==len(v)
        rec=dict(d=c['d'],step=c['step'],reps=c['reps'],arms=[])
        mm=m.mean(0);rr=R.mean(0)
        predictions=[(np.asarray([z[t]['path'] for z in b]),np.asarray([z[t]['hit'] for z in b])) for t in methods[:2]]
        predictions.extend(deterministic(c,p['m'],p['levels']))
        probs=predictions[0][1]
        cuts=np.array([z['full']['quantiles'] for z in b])
        covered=((m>=cuts[None,:,:,0])&(m<=cuts[None,:,:,2]))
        for j in range(3):
            x=b[j]['full']
            rec['arms'].append(dict(delta=b[j]['delta'],observed=[float(radius[:,j,-1].mean()),float(mm[j,-1]),float(rr[j,-1]),float(a[:,j,14].mean())],
                forecast=x['path'][-1],ode=b[j]['path'][-1],observed_hit=event[:,j,-1,:].mean(0).tolist(),forecast_hit=x['hit'][-1],
                covered=float(covered[:,j].mean()),stops=int(sum(a[:,j,6])),source=float(a[:,j,15].mean()),linear=x['linear'][-1]))
        out.append(rec)
        # Calculate nonlinear errors of empirical means inside each paired bootstrap.
        def meanerr(u,target):
            t=u-target
            # Avoid a large four-dimensional gather.
            weights=np.apply_along_axis(lambda z:np.bincount(z,minlength=len(u)),1,idx)/len(u)
            err=weights@t.reshape(len(t),-1)
            return np.mean(abs(err),axis=1)
        vals=[]
        for z,h in predictions:
            sq=(event-h)**2
            scores=sq.mean(axis=(1,2))[idx].mean(1)
            def byseed(w):return w.reshape(len(v),-1).mean(1)[idx].mean(1)
            vals.append(np.column_stack([meanerr(m,z[:,:,1]),meanerr(R,z[:,:,2]),meanerr(radius,z[:,:,0]),meanerr(a[:,:,14],z[:,-1,3]),
                        scores,byseed(sq[:,:,-1,1]),byseed((m-z[:,:,1])**2),meanerr(R[:,:,-1],z[:,-1,2])]))
        samples.append(np.array(vals))
        def comp(u):return u[:,0]-u[:,1]
        con=np.column_stack([comp(m[:,:,-1]),comp(R[:,:,-1]),comp(a[:,:,14]),comp(event[:,:,-1,1]),covered.mean((1,2))])
        groups.append(con[idx].mean(1))
        if i%2:
            zprev=prev
            effect=np.column_stack([m[:,0,-1]-zprev[0],R[:,0,-1]-zprev[1],a[:,0,14]-zprev[2],
                         m[:,0,7]-zprev[0],R[:,0,7]-zprev[1]])
            pairs.append(effect[idx].mean(1))
        else:prev=m[:,0,-1],R[:,0,-1],a[:,0,14]
    grid=np.mean(samples,axis=0)
    def iq(v):
        return dict(point=v[0].tolist(),ci=np.quantile(v[1:],[.025,.975],axis=0).tolist())
    scores={k:iq(t) for k,t in zip(methods,grid)}
    contrast={k:iq(grid[0]-t) for k,t in zip(methods,grid) if k!='full'}
    return dict(cells=out,groups=len(y)//3,networks=len(y),updates=sum(3*v['reps']*v['cap'] for v in p['cells']),
            seconds=sum(json.load(open(r/'timing.json'))),stops=int(sum(y[:,6])),sensitivity=float(np.max(y[:,16])),
            refinement={k:max(c['forecasts'][0]['sensitivity'][k] for c in p['cells']) for k in ('path','hit')},
            metrics=metrics,scores=scores,contrasts=contrast,
            paired='negative minus positive m,R,pair,hit20 and whole-sample coverage',
            paired_all=iq(np.mean(groups,axis=0)),paired_fast=iq(np.mean(groups[::2],axis=0)),
            paired_slow=iq(np.mean(groups[1::2],axis=0)),
            rate='slow minus fast negative channel m,R,pair at same scaled time and m,R at same cost',
            rate_all=iq(np.mean(pairs,axis=0)),rate_by_d=[iq(x) for x in pairs])
if __name__=='__main__':
    if sys.argv[1]=='freeze':freeze(name,plan(),sources)
    elif sys.argv[1]=='run':run()
    elif sys.argv[1]=='report':print(json.dumps(score(),indent=2))
    else:raise ValueError('freeze, run or report')
