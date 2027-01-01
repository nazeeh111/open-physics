"""Change layer assignments in the non-strip crossing. Equal-volume Lloyd steps."""
from itertools import product,permutations
from pathlib import Path
from collections import Counter
import numpy as np
import json,sys
from scipy.spatial import HalfspaceIntersection,ConvexHull
from lattice import patch,decorate

def canonical(X,L):
    y=X@np.linalg.inv(L)
    return (y-np.floor(y+1e-11))@L

def group(L,tiles):
    """Isometries of the decorated tiling before the tile layers are exchanged."""
    assert np.max(abs(L@L.T-np.eye(2)*np.linalg.det(L)))<1e-10
    inv=np.linalg.inv(L)
    def signature(P):
        center=P.mean(axis=0)
        u=center@inv
        anchor=tuple(np.rint(((u+1e-8)%1-1e-8)*1e7).astype(int))
        return anchor,tuple(sorted(tuple(x) for x in np.rint((P-center)*1e7).astype(int)))
    ids={signature(P):j for j,(_,P) in enumerate(tiles)}
    assert len(ids)==len(tiles)
    center=tiles[0][1].mean(axis=0)
    G=set()
    for p in permutations(range(2)):
        for s in product((-1,1),repeat=2):
            R=inv@(np.eye(2)[list(p)]*s)@L
            for _,dest in tiles:
                if len(dest)!=4:continue
                t=dest.mean(axis=0)-center@R
                image=tuple(ids.get(signature(P@R+t)) for _,P in tiles)
                if None not in image:
                    assert len(set(image))==len(tiles)
                    G.add(image)
    return sorted(G)

def masks(L,tiles):
    G=group(L,tiles)
    assert G
    reps=[]
    for bits in product((0,1),repeat=len(tiles)):
        orbit={tuple(v^bits[j] for j in g) for g in G for v in (0,1)}
        if bits==min(orbit):reps.append((bits,len(orbit)))
    assert sum(w for _,w in reps)==2**len(tiles)
    return G,reps

def neighbors(X,L):
    n=len(X)
    y=X@np.linalg.inv(L)
    d=y[None]-y[:,None]
    d-=np.rint(d)
    # Each omitted image is at least 2.5 times the shortest singular value away.
    cutoff=min(3.5,2.5*np.linalg.svd(L,compute_uv=False).min())
    copies=np.array(list(product(range(-2,3),repeat=3)))
    G=[]
    for i in range(n):
        u=(d[i]+copies[:,None,:])@L
        q=np.sum(u*u,axis=2)
        keep=(q>1e-12)&(q<cutoff**2)
        assert np.sum(q<=1e-12)==1
        G.append((u[keep],q[keep],np.where(keep)[1]))
    return G,cutoff

def equal_centroids(X,L,h):
    """Direct volume and centroid integrations over cones to the site."""
    G,cutoff=neighbors(X,L)
    n=len(X)
    for step in range(14):
        V=np.zeros(n);A=np.zeros(n)
        J=np.zeros((n,n))
        shift=np.zeros_like(X)
        for i,(D,d2,j) in enumerate(G):
            b=(d2+h[i]-h[j])*.5
            assert b.min()>0
            pts=HalfspaceIntersection(np.column_stack((D,-b)),np.zeros(3)).intersections
            assert np.max(np.linalg.norm(pts,axis=1))*2*cutoff+np.ptp(h)<cutoff**2
            hull=ConvexHull(pts)
            triangles=pts[hull.simplices]
            volumes=np.abs(np.linalg.det(triangles))/6
            V[i]=volumes.sum()
            assert abs(V[i]-hull.volume)<1e-10
            A[i]=hull.area
            sums=triangles.sum(axis=1)
            shift[i]=(volumes@sums)/(4*V[i])
            slack=b-sums@D.T/3
            k=np.argmin(slack,axis=1)
            assert np.max(np.abs(slack.min(axis=1)))<1e-8
            # For this triangle area/(2d) = 3*volume/(2b).
            c=np.bincount(j[k],3*volumes/(2*b[k]),minlength=n)
            J[i,i]=c.sum()
            J[i]-=c
        assert abs(V.sum()-n)<1e-8
        if np.max(abs(V-1))<1e-10:
            return h,A.mean(),shift
        assert np.max(abs(J-J.T))<1e-7
        dh=np.r_[0,np.linalg.solve(J[1:,1:],1-V[1:])]
        alpha=1.
        for i,(D,d2,j) in enumerate(G):
            c=dh[j]-dh[i]
            use=c>1e-10
            if np.any(use):
                alpha=min(alpha,.8*np.min((d2+h[i]-h[j])[use]/c[use]))
        h=h+alpha*dh
    raise ArithmeticError('weights did not converge')

def improve(X,L,steps=6):
    h=np.zeros(len(X));history=[]
    for it in range(steps+1):
        h,cost,shift=equal_centroids(X,L,h)
        history.append(float(cost))
        if it<steps:X=canonical(X+shift,L)
    return X,h,history

def assess(X,L,label):
    X,h,cost=improve(X,L)
    r=dict(name=label,N=len(X),history=cost,positions=X.tolist(),periods=L.tolist(),
           flat=cost[-1],weights=h.tolist())
    return r

def screen(output):
    L,tiles=patch(1,1)
    G,reps=masks(L,tiles)
    print('group',len(G),'representatives',len(reps),flush=True)
    with Path(output).open('x') as f:
        for bits,w in reps:
            if sum(bits)==0:continue
            label='mask-'+''.join(map(str,bits))
            X,M,_=decorate(L,tiles,np.flatnonzero(bits))
            z=2/M[2,2]
            strain=np.diag([z**(-.5),z**(-.5),z])
            r=assess(X@strain,M@strain,label)
            r['multiplicity']=w
            print(label,w,len(X),r['history'][0],r['flat'],flush=True)
            f.write(json.dumps(r,separators=(',',':'),allow_nan=False)+'\n');f.flush()
if __name__=='__main__':screen(sys.argv[1])
