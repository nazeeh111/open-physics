"""Periodic A15 power diagram, in an infinite lift. Coordinate units = cell volume^(1/3)."""
import itertools
from functools import lru_cache
import numpy as np
from collections import namedtuple
S=np.array([[0,0,0],[1,1,1],[.5,0,1],[1.5,0,1],[1,.5,0],[1,1.5,0],[0,1,.5],[0,1,1.5]])
W=np.r_[0.,0.,np.full(6,1.25-2**(1/3))]
Star=namedtuple('Star','indices shifts offsets vertices triples faces')
@lru_cache(None)
def cell(i):
    T=np.array(list(itertools.product(range(-1,2),repeat=3)))
    L=S[None,:,:]+2*T[:,None,:]-S[i]
    p,q=np.where((L**2).sum(axis=2)<1.8)
    o=np.argsort((L[p,q]**2).sum(axis=1),kind='stable')
    O=T[p[o]]
    X=L[p[o],q[o]]
    J=q[o]
    assert J[0]==i and len(J)==(13 if i<2 else 15)
    b=((X**2).sum(axis=1)+W[i]-W[J])/2
    tri=np.array(list(itertools.combinations(range(1,len(X)),3)))
    tri=tri[abs(np.linalg.det(X[tri]))>1e-6]
    v=(np.linalg.inv(X[tri]) @ b[tri,:,None] if False else np.linalg.inv(X[tri]) @ b[tri][...,None])[...,0]
    ok=(v@X.T-b).max(axis=1)<1e-8
    v=v[ok];tri=tri[ok]
    F=[]
    for j in range(1,len(X)):
        ind=np.flatnonzero((tri==j).any(axis=1))
        r=v[ind]-v[ind].mean(axis=0)
        u=r[0]/np.linalg.norm(r[0])
        w=np.cross(X[j],u)/np.linalg.norm(X[j])
        F.append(ind[np.argsort(np.arctan2(r@w,r@u))])
    assert len(v)==(20 if i<2 else 24)
    return Star(J,O,X,v,tri,F)

def vertex_map(c):
    """Derivative with respect to affine perturbations u_j.(x-s_j)+b_j of the power scores."""
    n=4*len(c.indices)
    g=np.zeros((len(c.vertices),3,n))
    for t,(r,tri) in enumerate(zip(c.vertices,c.triples)):
        y=np.zeros((3,n))
        y[:,:3]=r; y[:,3]=1
        for k,j in enumerate(tri):
            y[k,4*j:4*j+3]=c.offsets[j]-r
            y[k,4*j+3]=-1
        g[t]=np.linalg.solve(c.offsets[tri],y)
    return g
def lattice_key(r):
    o=np.floor((r+1e-7)/2).astype(int)
    return tuple(np.rint((r-2*o)*1e7).astype(int)),o

def torus():
    """46 vertices and 54 oriented polygons, each with a consistent lift."""
    pos=[]; lookup={};faces=[]
    for i in range(len(S)):
        c=cell(i)
        for j,fi in enumerate(c.faces,1):
            if c.indices[j]<i: continue
            vv=[]
            for a in fi:
                r=S[i]+c.vertices[a]
                k,t=lattice_key(r)
                if k not in lookup:
                    lookup[k]=len(pos);pos.append(r-2*t)
                vv.append((lookup[k],t))
            faces.append((i,int(c.indices[j]),c.shifts[j],vv))
    assert len(pos)==46 and len(faces)==54
    return np.array(pos),faces
if __name__=='__main__':
    print(len(torus()[0]),len(torus()[1]))
