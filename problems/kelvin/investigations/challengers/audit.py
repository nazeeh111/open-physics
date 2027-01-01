"""Independent numerical checks. No imports from the film or power solvers."""

if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')

from collections import Counter
from itertools import product
from pathlib import Path
import json,sys
import numpy as np
from scipy.spatial import HalfspaceIntersection,ConvexHull

def power(r):
    X=np.array(r['positions']);L=np.array(r['periods']);h=np.array(r['weights'])
    T=np.array(list(product((-1,0,1),repeat=3)))
    cutoff=1.5*np.linalg.svd(L,compute_uv=False).min()
    s=X@np.linalg.inv(L)
    shapes=[];vol=[];area=[];faces=[]
    for i,x in enumerate(X):
        shifts=T[:,None,:]-np.rint(s-s[i]).astype(int)
        D=X-x+shifts@L
        d2=(D*D).sum(axis=2)
        assert (d2<1e-12).sum()==1
        mask=(d2>=1e-12)&(d2<=cutoff**2)
        active=D[mask]
        indices=np.nonzero(mask)[1]
        b=.5*(d2[mask]+h[i]-h[indices])
        assert b.min()>0
        V=HalfspaceIntersection(np.column_stack((active,-b)),np.zeros(3)).intersections
        assert cutoff**2>2*cutoff*np.linalg.norm(V,axis=1).max()+np.ptp(h)
        hull=ConvexHull(V)
        area.append(hull.area);vol.append(hull.volume)
        slack=b[:,None]-active@V.T
        assert slack.min()>-1e-8
        ids=slack<1e-8
        assert np.all(ids.sum(axis=0)==3)
        counts=ids.sum(axis=1)
        shapes.append(int((counts>0).sum()))
        for j,t,k in zip(indices,shifts[mask],counts):
            if not k:continue
            assert k>=3
            if (i,j,*t)<(j,i,*-t):faces.append((i,int(j),*map(int,t),int(k)))
    assert abs(np.linalg.det(L)-len(X))<1e-8
    assert shapes==r['types'] and np.max(np.abs(np.array(vol)-1))<1e-8
    assert abs(np.mean(area)-r['flat'])<1e-9
    return sorted(faces)

def basis(q):
    # Integrate in barycentric coordinates (1-u-v,u,v) with v in [0,1-u].
    t,w=np.polynomial.legendre.leggauss(q)
    t=.5*(1+t);w=.5*w
    u,v=np.meshgrid(t,t,indexing='ij')
    w=(np.outer(w,w)*(1-u)).ravel()
    u=u.ravel();v=(1-u)*v.ravel();r=1-u-v
    N=np.array([r*(2*r-1),4*r*v,v*(2*v-1),4*r*u,4*u*v,u*(2*u-1)])
    U=np.array([1-4*r,-4*v,0*u,4*(r-u),4*v,4*u-1])
    V=np.array([1-4*r,4*(r-v),4*v-1,-4*u,4*u,0*v])
    return w,N.T,U.T,V.T

def integrate(r,file,faces):
    with np.load(file,allow_pickle=False) as f:
        X=f['sites'];L=f['periods'];F=f['faces'];Y=f['nodes']
    assert sorted(map(tuple,F.tolist()))==faces
    assert abs(np.linalg.det(L)-len(X))<1e-8
    ids=np.repeat(F,F[:,-1],axis=0)
    assert len(ids)==len(Y)
    w,N,U,V=basis(11)
    vol=np.zeros(len(X));area=np.zeros(len(X));low=1e10
    for c in range(0,len(Y),160):
        y=Y[c:c+160];z=ids[c:c+160]
        normal=np.cross(U@y,V@y)
        a=np.linalg.norm(normal,axis=2)@w
        for side in (0,1):
            sites=X[z[:,side]]+side*z[:,2:5]@L
            cones=np.sum((N@y-sites[:,None,:])*normal,axis=2)*(1-2*side)
            low=min(low,float(cones.min()))
            np.add.at(vol,z[:,side],(cones@w)/3)
            np.add.at(area,z[:,side],a)
    assert low>0 and np.max(abs(vol-1))<1e-8
    assert np.max(abs(area-r['p2']['site_area']))<1e-9
    assert abs(np.mean(area)-r['p2']['cost'])<1e-10
    return np.mean(area),np.max(abs(vol-1)),low

def main(ledger):
    for line in ledger.read_text().splitlines():
        r=json.loads(line)
        F=power(r)
        if 'p2' not in r:
            print(r['name'],'power only',flush=True);continue
        a,v,q=integrate(r,ledger.parent/(r['name']+'.npz'),F)
        print(r['name'],r['N'],'area',format(a,'.13f'),'volume error',format(v,'.2g'),
              'minimum sampled cone',format(q,'.6f'),flush=True)

if __name__=='__main__':
    for path in sys.argv[1:]:main(Path(path))
