"""Reproducible search over cubic orbit combinations. Run after compiling poly.cpp."""
import argparse, json
from collections import Counter
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from cubic import Sites,orbit,families,controls

def cases(group,low,high,dmax,rmax):
    catalog=families(group)
    entries=[(code,orbit(group,code)) for code in catalog]
    def generate(k=0,chosen=(),n=0,d=0):
        if low<=n<=high and d<=dmax:yield chosen
        if len(chosen)==rmax:return
        for j in range(k,len(entries)):
            _,(X,Z)=entries[j]
            if n+len(X)>high or d+Z.shape[2]>dmax:continue
            yield from generate(j+int(Z.shape[2]==0),(*chosen,j),n+len(X),d+Z.shape[2])
    for chosen in generate():
        yield chosen,[entries[k][0] for k in chosen],Sites([entries[k][1] for k in chosen])

def preselect(S,rng,num):
    # Independent random orbital parameters. Score by a finite-range
    # repulsion, using the nearest periodic image of each pair.
    n,d,a=S.n,S.d,S.a
    if not d:
        if S.closest([])>.77:yield np.zeros(0)
        return
    # Only one representative from each orbit is needed here.
    ii=np.repeat(S.rep,n);jj=np.tile(np.arange(n),len(S.rep))
    active=(ii!=jj)
    ii,jj=ii[active],jj[active]
    weight=S.counts[np.searchsorted(S.rep,ii)]
    B=S.X[ii]-S.X[jj]
    C=S.J[ii]-S.J[jj]
    D=C.reshape(-1,d)
    def pair(u):
        Y=B+(D@u).reshape(-1,3)
        Y-=a*np.rint(Y/a)
        w=np.minimum(np.einsum('ij,ij->i',Y,Y)-1.23,0.)
        return np.dot(weight,w*w),4*((w*weight)[:,None]*Y).ravel()@D
    count=max(96,72*d*d)
    u=rng.random((count,d))
    scores=[]
    for s in range(0,count,256):
        Y=B+(u[s:s+256]@D.T).reshape(-1,len(B),3)
        Y-=a*np.rint(Y/a)
        cost=np.minimum(np.einsum('kij,kij->ki',Y,Y)-1.23,0.)**2@weight
        scores.extend(cost)
    best=[]
    for k in np.argsort(scores)[:max(num,2)]:
        v=u[k]
        result=minimize(pair,v,jac=True,method='L-BFGS-B',
                        options={'maxiter':40,'gtol':2e-7,'ftol':1e-11,'maxls':15})
        v=result.x
        if S.closest(v)<.77:continue
        if any(abs(result.fun-c)<1e-7 for c in best):continue
        best.append(result.fun)
        yield v

def screen(S,u):
    start=S.objective(u)[0]
    if start>5.68:return
    if S.d:
        opt=minimize(S.objective,u,jac=True,method='L-BFGS-B',
            options={'maxiter':70, 'ftol':5e-14, 'gtol':3e-8,'maxls':24})
        v=opt.x
    else:v=u
    value,g,h=S.solve(v)
    return dict(N=S.n,flat=value,gradient=float(np.linalg.norm(g)),initial=start,
                start=list(u),u=list(v),nearest=S.closest(v),power=list(h))

def run(args):
    out=Path(args.out)
    assert not out.exists(),f'{out} already exists'
    ngen=ntry=nkeep=0
    with out.open('x') as f:
        for name,S in controls().items():
            item=dict(name=name,**screen(S,np.empty(0)))
            f.write(json.dumps(item)+'\n')
        for group in args.groups:
            seen=set()
            rng=np.random.default_rng([args.seed,*group.encode('ascii')])
            counts=Counter()
            for chosen,codes,S in cases(group,args.low,args.high,args.dim,args.orbits):
                ngen+=1
                counts['combinations']+=1
                if not S.d and not args.fixed:continue
                for u in preselect(S,rng,args.starts):
                    ntry+=1
                    counts['starts']+=1
                    row=screen(S,u)
                    if row is None:continue
                    counts['optimized']+=1
                    key=(S.n,round(row['flat'],8),round(row['nearest'],5))
                    if key in seen or row['flat']>args.cap:continue
                    seen.add(key)
                    label=group+'-'+'_'.join(map(str,chosen))+'-'+str(ntry)
                    item=dict(name=label,group=group,orbits=[list(map(int,c)) for c in codes],**row)
                    f.write(json.dumps(item,allow_nan=False)+'\n')
                    f.flush()
                    counts['recorded']+=1
                    nkeep+=1
                    if row['flat']<5.313:
                        print(label,S.n,round(row['flat'],10),round(row['gradient'],6),flush=True)
            print(group,dict(counts),flush=True)
    print('Totals',ngen,ntry,nkeep,flush=True)

def decode(r):
    if 'group' in r:return Sites([orbit(r['group'],tuple(c)) for c in r['orbits']])
    return controls()[r['name']]

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('groups',nargs='+')
    ap.add_argument('--low',type=int,default=6)
    ap.add_argument('--high',type=int,default=40)
    ap.add_argument('--dim',type=int,default=7)
    ap.add_argument('--orbits',type=int,default=4)
    ap.add_argument('--starts',type=int,default=8)
    ap.add_argument('--seed',type=int,default=551213)
    ap.add_argument('--cap',type=float,default=5.43)
    ap.add_argument('--fixed',action='store_true')
    run(ap.parse_args())
