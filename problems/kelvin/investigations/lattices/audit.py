"""Independent hull areas for the retained screen. Native check of rational sites."""
from itertools import product
from collections import Counter
import numpy as np
from scipy.spatial import HalfspaceIntersection,ConvexHull
from check import rows
from screen import decode
from stacks import equal
from forty import Q,SEEDS,W,EPS,orbit

def hulls():
    images=np.array(list(product((-1,0,1),repeat=3)))
    records=rows('cubic.jsonl')
    count=0
    worstV=worstA=0.
    for name,r in records.items():
        S=decode(r)
        X=S.pos(r['u'])
        h=np.array(r['power'])[S.labels]
        A=[]
        for i,x in enumerate(X):
            D=X-x
            D-=S.a*np.rint(D/S.a)
            Y=(D[None]+images[:,None,:]*S.a).reshape(-1,3)
            d=np.einsum('ij,ij->i',Y,Y)
            keep=d>0
            assert np.sum(~keep)==1
            b=.5*(d+h[i]-np.tile(h,len(images)))
            assert b[keep].min()>0
            pts=HalfspaceIntersection(np.column_stack((Y[keep],-b[keep])),np.zeros(3)).intersections
            cutoff=1.5*S.a
            assert 2*cutoff*np.max(np.linalg.norm(pts,axis=1))+np.ptp(h)<cutoff**2
            hull=ConvexHull(pts)
            worstV=max(worstV,abs(hull.volume-1))
            A.append(hull.area)
            count+=1
        err=abs(np.mean(A)-r['flat'])
        worstA=max(worstA,err)
        assert err<1e-8 and worstV<1e-8,(name,err,worstV)
    print('cubic records',len(records),'cells',count,'max area difference',worstA,'max volume error',worstV,flush=True)

def forty():
    P=[orbit(t) for t in SEEDS]
    X=np.array([x for p in P for x in p],dtype=float)/Q
    a=40**(1/3)
    Y,h=equal(X*a,np.eye(3)*a)
    flat=float(np.mean([y[1] for y in Y]))
    expected=np.repeat(np.array(W)/Q,[len(p) for p in P])
    delta=float(np.max(abs((h-h[-1])/a**2-expected)))
    assert delta<EPS/Q
    assert Counter(len(y[3]) for y in Y)=={13:32,16:8}
    assert 5.322027940357<flat<5.322027941660
    print('rational sites',flat,'max weight offset from box center',delta,flush=True)

def rotations():
    worst=0.
    records=rows('rotate.jsonl')
    for name,r in records.items():
        X,L=np.array(r['points']),np.array(r['periods'])
        Y,h=equal(X,L)
        flat=float(np.mean([y[1] for y in Y]))
        worst=max(worst,abs(flat-r['flat']))
        assert worst<1e-8,(name,worst)
    print('rotation records',len(records),'max area difference',worst,flush=True)
if __name__=='__main__':
    forty()
    hulls()
    rotations()
