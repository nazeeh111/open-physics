"""Independent finite identities behind the proofs. No duration extrapolations."""
from collections import Counter
from itertools import product,combinations
from math import gcd, log,exp
import json
import numpy as np
from scipy.sparse import coo_matrix,eye,diags,bmat
from thermal import ROOT,basis
from compact import sp
from haah import actions,bits,apply

def integral(L):
    """Mixed-order 3-torus. Use exact integer multiples of rational characters."""
    m=72; local=[12,18,24]; N=L**3; n=3*N
    d=np.repeat(local,N); D=np.tile(d,2)
    def edge(p,i):
        a,b,c=p%L
        return int(i*N+(a*L+b)*L+c)
    col=[];unit=np.eye(3,dtype=int)
    for p0 in product(range(L),repeat=3):
        p=np.array(p0)
        for i in range(3):col.append([(edge(p,i),6)])
        col.append([(edge(p,i),1) for i in range(3)]+[(edge(p-unit[i],i),-1) for i in range(3)])
        for i,j in ((0,1),(1,2),(2,0)):
            face=[edge(p,i),edge(p+unit[i],j),edge(p+unit[j],i),edge(p,j)]
            col.append([(u+n,(1 if t<2 else -1)*d[u]//6) for t,u in enumerate(face)])
    g=len(col)
    ind=[(r,j,v) for j,s in enumerate(col) for r,v in s]
    row,j0,data=zip(*ind)
    S=coo_matrix((data,(row,j0)),shape=(2*n,g),dtype=np.int64).tocsr()
    I=eye(n,dtype=np.int64)
    J=bmat([[None,I],[-I,None]],format='csr')
    A=diags(m//D,dtype=np.int64)
    E=(S.T@A@J).tocsr()
    F=(E@S).tocsr()
    assert np.all(F.data%m==0)
    F.data//=m
    # J maps the lower component of d2^T w to its physical representative.
    sheets=[];loops=[]
    for a in range(3):
        sh=np.zeros(2*n,np.int64); z=sh.copy()
        for p in product(range(L),repeat=3):
            i=edge(np.array(p),a)
            if p[a]==0: sh[i]=1
            if sum(p)==p[a]:z[n+i]=local[a]//6
        assert np.all((E@sh)%m==0) and np.all((E@z)%m==0)
        sheets.append(sh);loops.append(z)
    assert np.array_equal((np.array(sheets)@A@J@np.array(loops).T)%m,np.eye(3,dtype=int)*(m//6))
    rng=np.random.default_rng(4937+L)
    den=7*m
    for _ in range(50):
        y=rng.integers(6,size=6)@np.array(sheets+loops)
        u=rng.integers(6,size=6)@np.array(sheets+loops)+S@rng.integers(-2,3,size=g)
        theta=rng.integers(-15,16,size=g)
        w_p=-(den//D)*(J@y)+E.T@theta
        w_g=m*theta
        tg=S.T@w_p-F.T@w_g
        tp=D*w_p+J@(S@w_g)
        assert np.all(tg%den==0) and np.all(tp%den==0)
        assert np.array_equal(J@tp,den*y)
        assert np.all(E@(J@tp)+m*tg==0)
        assert np.all((E@u)%m==0)
        assert tp@((den//D)*u)==den*(w_p@u-w_g@(E@u//m))
    return dict(L=L,sites=n,checks=g,trials=50,dimensions=local,modulus=m)

def swap(m,d):
    """Enumerate every coefficient tuple for a two-row strip over Z/m.
    K=(Z/d)^2, transfer is minus swap, with d dividing m.
    Repeated columns represent independent correction variables.
    """
    assert m%d==0
    n=m**4;Z=np.array(list(product(range(m),repeat=4)),dtype=np.int64)
    powers=m**np.arange(3,-1,-1)
    def idx(x):return (x%m)@powers
    def H(x):return (x[...,:2]-x[...,2:][...,::-1])%d
    def ind(x):return (H(x)@np.array([d,1])).astype(int)
    def D(x):
        a=x[...,0];b=x[...,2]
        return np.stack([b+d*x[...,1],a+d*x[...,3],a,b],axis=-1)%m
    assert np.all(H(D(Z))==0)
    mult=(d*d)
    assert np.count_nonzero(idx(D(Z))==0)==mult
    u=.85
    pi=np.where(Z==0,1-u+u/m,u/m).prod(axis=1)
    mu=np.bincount(ind(Z),weights=pi,minlength=d*d)
    assert mu.min()*d*d>=.5 and mu.max()*d*d<=1.5
    r=np.array([1,1,0,0]);a=np.array([0,2,1,1])%m
    # v, v' fresh with aggregates displaced by a, a+r relative to baseline b.
    # Generate the exact joint probability of (v,t) after integrating out b.
    v=np.repeat(Z,n,axis=0);t=np.tile(Z,(n,1));vp=(v+r+D(t))%m
    prob=pi[idx(v)]*pi[idx(vp)]*mu[ind(v-a)]/mu[ind(v)]/mu[ind(vp)]/mult
    assert abs(prob.sum()-1)<1e-12
    worst=0.;cases=0
    for cut in range(5):
        proj=np.arange(4)<cut
        partial=D(t*proj);r1=r*int(cut>=2)  # a single parity-preserving physical pair
        c=(v+partial+r1)%m;w=(vp-partial-r1)%m
        assert np.all((w-c-r+2*r1-D(t*(1-2*proj)))%m==0)
        assert np.all(H(w-c-r+2*r1)==0)
        counts=np.bincount(idx(c)*n+idx(w))
        assert np.all(counts[counts>0]==mult)
        got=np.bincount(idx(c),weights=prob,minlength=n)
        worst=max(worst,float(max(got/pi)))
        # Check the entire correlated reweighting on a constrained syndrome slice.
        if m==2:
            theta=.0001
            g=np.exp(theta*np.cos(np.pi*(Z-np.roll(Z,1,axis=1))).sum(axis=1))
            w0=g.reshape([m]*4)
            for axis in range(4):
                w0=(w0-u*w0.mean(axis=axis,keepdims=True))/(1-u)
            w0=w0.ravel(); assert min(w0)>0
            for s in Z:
                assert abs(pi@w0[idx(s-Z)]-g[idx(s)])<1e-12
            direct=np.zeros(n)
            for s in Z:
                if s.sum()%2:continue
                for i,b in enumerate(Z):
                    vi=ind(v)==ind(b+a)
                    wgt=pi[i]*w0[idx(s-b)]*pi[idx(v)]*pi[idx(vp)]*vi/(mu[ind(v)]*mu[ind(vp)]*mult)
                    direct+=np.bincount(idx(s+c-b),weights=wgt,minlength=n)
            for j,s in enumerate(Z):
                expected=0 if s.sum()%2 else got@w0[idx(s-Z)]
                assert abs(direct[j]-expected)<2e-12,(m,d,cut,j,direct[j],expected)
                cases+=1
    return dict(m=m,d=d,kernel=mult,profile_cuts=5*n*n,physical_cases=cases,
                maximum_to_product=worst,relative_deviation=float(max(abs(mu*d*d-1))))

def density_expansion():
    """Check the positivity proof beyond independent physical shifts."""
    rng=np.random.default_rng(8834)
    maxerr=0.;minimum=1.e9
    for m,n in [(2,9),(3,6),(4,5)]:
        V=np.array(list(product(range(m),repeat=n)))
        idx=lambda X:(X%m)@(m**np.arange(n-1,-1,-1))
        # Nearest-neighbor interaction plus fields, overlapping generator supports.
        G=np.exp(.7*np.sum(np.cos(2*np.pi*(V-np.roll(V,1,axis=1))/m)
                            +.15*np.cos(2*np.pi*V/m),axis=1))
        hyper=[]
        for _ in range(n+3):
            v=np.zeros(n,dtype=int)
            v[rng.choice(n,size=2,replace=False)]=rng.integers(1,m,size=2)
            hyper.append(np.array([idx(V-j*v) for j in range(m)]))
        W=G.copy();u=.0005
        for p in hyper:W=(W-u*W[p].mean(axis=0))/(1-u)
        minimum=min(minimum,float(min(W/G)))
        assert np.all(W>0)
        for p in hyper:W=(1-u)*W+u*W[p].mean(axis=0)
        maxerr=max(maxerr,float(max(abs(W/G-1))))
    assert maxerr<1e-11
    return dict(minimum_inverse_ratio=minimum,relative_residual=maxerr)

def planes():
    """Exhaust all binary rank-3 isotropic spans on four qubits.
    Enumerate allowed cheap syndromes and verify a rank≤2 selection."""
    n=4;seen=set(); full=0; tested=set(); nonmatch=0
    def grow(B,piv):
        if len(B)==3:
            yield B;return
        for row in range((1<<piv) if piv else 1,256):
            if row.bit_length()<=piv:continue
            if any(row>>(u.bit_length()-1)&1 for u in B):continue
            if any(sp(row,u,n) for u in B):continue
            yield from grow(B+[row],row.bit_length())
    for B in grow([],0):
        seen.add(tuple(B))
        P=[tuple(sorted(sum(sp(q<<i,b,n)<<j for j,b in enumerate(B)) for q in [1,16,17])) for i in range(n)]
        if any(0 in t for t in P):continue
        full+=1
        P=tuple(sorted(P))
        for mask in range(1<<7):
            C=tuple(tuple(y for y in t if mask>>(y-1)&1) for t in P)
            if not all(C) or (P,mask) in tested:continue
            tested.add((P,mask))
            choices=[w for w in product(*C) if len(basis(w))<=2]
            assert choices
            if min(len(set(w)) for w in choices)>2:nonmatch+=1
    assert len(seen)==11475 and full==2268
    return dict(spans=len(seen),full=full,choices=len(tested),three_labels=nonmatch)

def main():
    out=dict(integral=[integral(x) for x in [2,3,4,6]],
             swaps=[swap(m,d) for m,d in [(2,2),(3,3),(4,2)]],
             positivity=density_expansion(),planes=planes())
    (ROOT/'runs'/'identities.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':main()
