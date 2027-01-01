"""Reconstruct matched measurements for the focused manuscripts."""
from pathlib import Path
import numpy as np
import buffer,word,even,spin,relay,labelorder
from labelmoments import skill
from ledger import trial,verify

def record(i):
    files=list(Path('runs').glob(str(i)+'-*/receipt.json'))
    assert len(files)==1
    r=files[0].parent
    return r,verify(r.name,True)
def rotation():
    r,p=record(41);out=[]
    for j,c in enumerate(p['cells']):
        z=np.load(r/f'cell_{j}.npz')['curve']
        for k,b in enumerate(c['forecasts']):
            m=z[k::3,:,2]
            assert m.shape==(c['reps'],len(c['grid']))
            out.append(dict(d=c['d'],step=c['step'],delta=b['delta'],n=len(m),x=[0.,*c['grid']],
                drift=np.r_[p['m'],np.asarray(b['path'])[:,1]],diffusion=np.r_[p['m'],np.asarray(b['full']['path'])[:,1]],
                observed=np.r_[p['m'],np.mean(m,axis=0)],bands=np.r_[[[p['m']]*2],np.asarray(b['full']['quantiles'])[:,[0,-1]]]))
    return out
def cycle():
    r,p=record(45);out=[]
    for j,c in enumerate(p['cells']):
        _,m,pair,_,_=buffer.loadcell(p,r,j)
        y=np.mean(.5+2*(np.arcsin(np.clip(m,-1.,1.))/np.pi)**2,axis=0)
        out.append(dict(d=c['d'],n=len(m),B=c['B'],x=np.arange(1,c['t']+1),score=y,
           hit=[np.count_nonzero(np.any(m[:,k,:]**2>=.35,axis=1)) for k in range(5)]))
    return dict(labels=p['arms'],cells=out)
def source_loss():
    r,p=record(46);out=[]
    for j,c in enumerate(p['cells']):
        s,_,_,_,_=labelorder.loadcell(p,r,j);k=c['teacher']['k']
        risk=skill(c['teacher'],s[...,1],s[...,2],s[...,3])
        out.append(dict(d=c['d'],k=k,n=len(s),x=np.arange(1,p['checks']+1),c=c['c'],role=c['role'],
              cap=c['T'],prefix=c['prefix'],times=c['times'],mean=risk.mean(0),pred=[w['risk'] for w in c['forecasts']],
              sign=s[...,-1,1].mean(0),count=np.sum(risk[:,:,-1]<=.1,axis=0)))
    return dict(labels=p['arms'],cells=out)
def response():
    r,p=record(47);out=[]
    tables=word.score()['cells']
    for j,c in enumerate(p['cells']):
        z,*_=word.read(p,r,j)
        v=word.roll(z[:,:,0,:,4]-z[:,:,1,:,4])
        t=tables[j]
        arr=np.cumsum(v,axis=0)/np.arange(1,len(v)+1)[:,None,None]
        np.testing.assert_allclose(arr[-1],t['observed'],atol=1.e-14)
        out.append(dict(d=c['d'],n=len(v),c=c['c'],mean=arr.transpose(1,2,0),pred=c['full'],base=c['no_curvature'],ci=t['ci']))
    return dict(gauges=p['gauges'],pairs=p['blocks'],cells=out)
def passage(i):
    r,p=record(i);out=[]
    for j,c in enumerate(p['cells']):
        if i==50:
            unit=c['n'];full=True;g=spin.grid(c);z=spin.loadcell(p,r,j);kk=1
            pred=[a['linear'][kk] for a in c['forecast']];other=c['forecast'][0]['leading']
            labels=[a['name'] for a in c['arms']];level='.35';terminal=np.linalg.norm(z['curves'][:,:,-1],axis=-1)>=.35
            lens=list(range(len(labels)))
        else:
            unit=c['d'];full=c['raw'];labels=p['arms'];g=np.arange(unit,c['T']+1,unit)
            if i==48:
                z=even.loadcell(p,r,j);kk=2;level='.10';lens=[0]
                pred=[c['forecast'][kk]['path']];other=c['ablation']['path']
                terminal=(2.-2.*even.exact_kernel(p['f'],z['curves'][:,:,-1]))<=.10
            else:
                z=relay.loadcell(p,r,j);kk=1;level='.25';lens=[0,4]
                pred=[a[kk]['trajectory'] for a in c['forecast']];other=None
                terminal=(z['curves'][:,:,-1]**2).sum(-1)>=.25
        a=z['hit'][:,:,kk];cdf=np.mean((a[:,:,None]>=0)&(a[:,:,None]<=g),axis=0)
        assert (np.diff(cdf,axis=1)>=0.).all()
        assert (np.count_nonzero(a>=0,axis=0)>=terminal.sum(0)).all()
        out.append(dict(d=unit,x=g/unit,n=len(a),full=full,level=level,pred=pred,other=other,which=lens,
           measured=cdf,first=np.count_nonzero(a>=0,axis=0),end=terminal.sum(0),T=c['T']))
    return dict(labels=labels,cells=out)
def choose_source():
    import choice
    r,p=record(51)
    choice.check_lock(r,p)
    out=[]
    with np.load(r/'forecast_sets.npz') as a:
        for j,c in enumerate(p['cells']):
            pick=a['pick'+str(j)];conf=a['conf'+str(j)];J=choice.active(c)
            hit=pick==J[:,None]
            with np.load(r/choice.raw_file(c)) as z:
                pilot=.5+.5*p['lam']*choice.law.curve(np.sqrt(z['R'][:,0]),c['k'])*(J==0)
            fields=[]
            for k in [0,1]:
                indices=np.array_split(np.argsort(conf[:,k]),min(10,c['n']//15))
                fields.append(dict(mean=conf[:,k].mean(),rate=hit[:,k].mean(),
                    model=[conf[x,k].mean() for x in indices],actual=[hit[x,k].mean() for x in indices],
                    size=[len(x) for x in indices],brier=np.mean((conf[:,k]-hit[:,k])**2)))
            out.append(dict(d=c['d'],k=c['k'],full=c['full'],n=len(J),N=c['N'],a=c['a'],b=c['b'],pilot=pilot.mean(),fields=fields))
    return out
def assemble():
    return dict(pilot=choose_source(),rotation=rotation(),cycle=cycle(),label=source_loss(),response=response(),
                reflection=passage(48),relay=passage(49),spin=passage(50))
