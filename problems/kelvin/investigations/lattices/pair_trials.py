"""Compare legal uniform tilts, staggered tilts, and a reciprocal pattern."""
from itertools import product,permutations
from fractions import Fraction
import json,sys
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from geometry import S as reference
from rotate import cover,to_record
from spacing import rational_sites
from relax import run

def cyclic(sign):
    s=(5-np.sqrt(7))/8
    a=(5+np.sqrt(7))/8
    P=[np.zeros(3),np.ones(3)]
    for k in range(3):
        H=np.ones(3)-np.eye(3)[k]
        v=np.roll([0,a,sign*s],k)
        P.extend([H+v/2,H-v/2])
    return np.array(P)

def reciprocal(i):
    t=Fraction("0.2652743826101568")
    return np.array(rational_sites((i,0,0),t),float)-[2*i,0,0]

def mismatch(S,u):
    X=S.pos(u)
    a=S.a
    m=round(a/2)
    assert abs(2*m-a)<1e-10 and S.n==8*m**3
    shifts=2*np.array(list(product(range(m),repeat=3)))
    Y=(reference[None]+shifts[:,None]).reshape(-1,3)
    best=np.inf
    for perm in permutations(range(3)):
        Z=Y[:,perm]
        for anchor in Z[:8]:
            D=X[:,None]-X[0]+anchor-Z[None]
            D-=a*np.rint(D/a)
            distances=np.linalg.norm(D,axis=2)
            j=np.argmin(distances,axis=1)
            if len(set(j))==len(X):
                best=min(best,float(np.max(distances[np.arange(len(X)),j])))
    return best

def cases():
    yield 'uniform-plus',[cyclic(1)],0
    yield 'uniform-minus',[cyclic(-1)],0
    yield 'alternating',[cyclic(1),cyclic(-1)],3
    yield 'reciprocal',[reciprocal(0),reciprocal(1)],2

def generate(output):
    with Path(output).open('x') as file:
        for name,X,m in cases():
            S,L=cover(X,m)
            u=np.zeros(S.d)
            A,G,h=S.solve(u)
            points,periods=to_record(S,L,u)
            r=dict(name=name,N=len(points),flat=A,points=points,periods=periods)
            print(name,A,flush=True)
            file.write(json.dumps(r,separators=(',',':'),allow_nan=False)+'\n')
            opt=minimize(S.objective,u,method='L-BFGS-B',jac=True,
                         options={'maxiter':100,'gtol':5e-9,'ftol':1e-15})
            pts,T=to_record(S,L,opt.x)
            error=mismatch(S,opt.x)
            print('free',opt.fun,'max A15 displacement',error,flush=True)
            t=dict(name=name+'-free',N=len(pts),flat=float(opt.fun),
                   gradient=float(np.linalg.norm(opt.jac)),A15_displacement=error,points=pts,periods=T)
            file.write(json.dumps(t,separators=(',',':'),allow_nan=False)+'\n')
            file.flush()

if __name__=='__main__':
    source,results=sys.argv[1:]
    generate(source)
    run(source,results,[name+suffix for name,_,_ in cases() for suffix in ('','-free')])
