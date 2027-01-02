"""Propose a family of vector fields. All conclusions use verify.py instead."""
import argparse
from collections import defaultdict
from pathlib import Path
import lzma, sys
import numpy as np
import mesh as m
from mesh import c, UNIT


def norm(A):
    return np.linalg.norm(A, axis=-1, keepdims=True)


def unit(x):
    return x/norm(x)


def integrated(data,n):
    """Vector integrals against hat functions of a common fine triangulation."""
    w,k = m.stencil(n)
    hat = np.array(w,dtype=float)/float(k)
    I = np.array(m.charts(n))
    M = []
    for entry in data:
        z = np.zeros((len(m.nodes(6*n)),3))
        for p in range(36):
            scale,X,_,J = m.patch_geometry(entry,p)
            C = np.array([m.power_coefficients(axis,10) for axis in J],dtype=float)
            z[I[p]] += hat @ (C.T/float(scale**2))
        M.append(z)
    return np.array(M)


def boundary(data,n,M):
    """Solve one orthogonal fit at each joint node modulo translations."""
    A = defaultdict(lambda:defaultdict(lambda:np.zeros(3)))
    N = 6*n
    ids = m.index(N)
    for f,(z,mult,_,_) in enumerate(data):
        for g in c.GROUP:
            p,s,_ = g
            Ahat = M[f][:,p] * s * mult
            for u,v in m.outer(N):
                key, (i,j,*_) = m.seam(z,g,N,u,v)
                G = A[key]
                vec = Ahat[ids[u,v]]
                G[i] += vec
                G[j] -= vec
    P = {}
    for key,grad in A.items():
        sites = key[0]
        assert sorted(grad) == list(sites)
        C = np.array([grad[k] for k in sites])
        U,S,V = np.linalg.svd(C, full_matrices=False)
        r = len(sites)-1
        assert S[r-1] > S[0]*.05
        P[key]=dict(zip(sites,(U[:,:r] @ V[:r])/np.sqrt(2)))
    return P


def geometry(n):
    """Interpolate the graded face parameters on each chart."""
    sys.path.insert(0,str(m.ROOT/'investigations/tubes'))
    import labels
    N = 6*n
    s = np.zeros((len(m.nodes(N)),2))
    R = np.array(c.exps(n))/n
    for (_,_,_,grid),idx in zip(m.patches(),m.charts(n),strict=True):
        vertices = np.array([labels.grade(grid[i]) for i in (0,-1,6)])
        s[idx] = R @ vertices/labels.W
    return s


def triples(z,N,P,ident,param):
    edge = np.zeros((N+1,5,3))
    for b in range(N+1):
        key,sites = m.seam(z,ident,N,N-b,b)
        edge[b] = np.array([P[key].get(k,np.zeros(3)) for k in sites])
    # Choose the outward side of each tetrahedron at the ends.
    w = edge[1:-1]
    normal = unit(np.cross(w[:,1]-w[:,0], w[:,2]-w[:,0]))
    t = param[1:-1,None]
    for k,y,g in ((3,edge[0,3],1-2*t),(4,edge[-1,4],2*t-1)):
        direction = normal*np.sign(normal@y)[:,None]
        d = np.maximum(0,g)*direction/np.sqrt(24.)
        w[:,:3] -= d[:,None,:]
        w[:,k] = 3*d
    return edge


def design(data,n,M):
    P = boundary(data,n,M)
    N = 6*n
    ident = next(g for g in c.GROUP if g[0]==(0,1,2) and g[1]==(1,1,1))
    ids = m.index(N)
    edge_id = [ids[N-j,j] for j in range(N+1)]
    coords = geometry(n)
    param = coords[edge_id,1]
    assert np.all(np.diff(param)>0)
    s = coords.sum(axis=1)
    t = coords[:,1]/np.where(s==0,1,s)
    Y = np.zeros((len(data),len(ids),5,3))
    for f,(z,mult,_,_) in enumerate(data):
        edge = triples(z,N,P,ident,param)
        q = unit(M[f])
        for u,v in m.outer(N):
            key,(i,j,*_) = m.seam(z,ident,N,u,v)
            q[ids[u,v]] = P[key][i]-P[key][j]
        # On a face spoke, fade out all spectators and rotate the
        # incident difference to the fitted direction q.
        a = np.clip(np.searchsorted(param,t)-1,0,N-1)
        w = ((t-param[a])/(param[a+1]-param[a]))[:,None,None]
        Z = edge[a]*(1-w)+edge[a+1]*w
        Z /= norm(Z[:,0]-Z[:,1])[:,None,:]
        p = Z[:,0]-Z[:,1]
        v = np.cross(p,q)[:,None,:]
        u = np.cross(v,Z)
        b = 1+(p*q).sum(axis=-1)
        assert b.min() > 1
        rot = Z+u+np.cross(v,u)/b[:,None,None]
        T = q[:,None,:]*np.array([.5,-.5,0,0,0])[None,:,None]
        Y[f] = rot*s[:,None,None]+T*(1-s[:,None,None])
        Y[f,edge_id] = edge
    np.testing.assert_allclose(norm(Y[:,:,0]-Y[:,:,1]),1,atol=2e-13)
    return Y


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int)
    p.add_argument('out',type=Path)
    args = p.parse_args()
    assert 1<=args.n<=128 and not args.out.exists()
    data = m.get_data()
    M = integrated(data,args.n)
    print('unconstrained full flux',sum(z[1]*norm(x).sum() for z,x in zip(data,M))/4,flush=True)
    Y = design(data,args.n,M)
    d = Y[:,:,0]-Y[:,:,1]
    print('simplex full flux',sum(z[1]*np.sum(x*u) for z,x,u in zip(data,M,d))/4,flush=True)
    bounds = max(norm(Y[:,:,i]-Y[:,:,j]).max() for i,j in c.combinations(range(5),2))
    bound = max(bounds,norm(Y).max())
    print('maximum pair norm',bound,flush=True)
    assert bound < 1.0000001
    raw = np.rint(Y*((UNIT-3)/bound)).astype('<i4')
    comp=lzma.compress(raw.tobytes(),preset=4)
    args.out.write_bytes(comp)
    print('wrote',args.n,len(comp),'bytes')


if __name__=='__main__':
    main()
