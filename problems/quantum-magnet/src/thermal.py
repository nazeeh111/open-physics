"""Davies heat bath on CSS codes, counted in attempts per qubit per Pauli type.

The state of each independent classical process consists of the check syndrome
and one parity against the conjugate logical. We keep a completely mixed
spectator register. No information about the trajectory is used at readout.
"""
from itertools import product
import math
from pathlib import Path
import json
import numpy as np
from scipy.sparse import csr_matrix
from scipy.stats import poisson

ROOT=Path(__file__).resolve().parents[1]

def basis(rows):
    """Binary echelon basis, pivots are most significant bits."""
    d={}
    for row in rows:
        while row:
            j=row.bit_length()-1
            if j not in d:
                d[j]=row
                break
            row ^= d[j]
    return d

def kernel(rows,n):
    d=basis(rows)
    vec=[]
    for i in range(n):
        if i not in d:
            x=1<<i
            for j in sorted(d):
                x |= ((x&d[j]).bit_count()%2)<<j
            assert all((x&a).bit_count()%2==0 for a in d.values())
            vec.append(x)
    return vec

def reduce_word(x,d):
    for j in sorted(d,reverse=True):
        if x>>j & 1: x^=d[j]
    return x

def first_pair(X,Z,n):
    """First independent anticommuting pair in a fixed elimination order."""
    a=basis(X)
    x=next(v for v in kernel(Z,n) if reduce_word(v,a))
    z=next(v for v in kernel(X,n) if (x&v).bit_count()%2)
    return x,z

def code(model,L):
    assert L>=2
    sites=list(product(range(L),repeat=3))
    def bit(r,axis=0,offset=(0,0,0)):
        i,j,k=((v+d)%L for v,d in zip(r,offset))
        return 1 << (axis*L**3+(i*L+j)*L+k)
    def mask(seq):
        x=0
        for a in seq: x^=a
        return x
    e=[tuple(int(j==i) for j in range(3)) for i in range(3)]
    neg=lambda s:tuple(-a for a in s)
    X=[];Z=[]
    if model=='haah':
        n=2*L**3
        f=[(0,0,0)]+e
        g=[(0,0,0)]+[tuple(1-x for x in s) for s in e]
        for r in sites:
            X.append(mask(bit(r,i,h) for i,v in enumerate([f,g]) for h in v))
            Z.append(mask(bit(r,i,neg(h)) for i,v in enumerate([g,f]) for h in v))
        pair=first_pair(X,Z,n)
    elif model=='toric':
        n=3*L**3
        for r in sites:
            X.append(mask(bit(r,i)^bit(r,i,neg(e[i])) for i in range(3)))
            for i,j in [(0,1),(1,2),(2,0)]:
                Z.append(bit(r,i)^bit(r,j)^bit(r,i,e[j])^bit(r,j,e[i]))
        pair=mask(bit(r) for r in sites if r[0]==0), mask(bit((i,0,0)) for i in range(L))
    elif model=='ising':
        n=L**3
        for r in sites:
            for h in e:
                Z.append(bit(r)^bit(r,0,h))
        pair=(1<<n)-1,1
    else: raise ValueError(model)
    x,z=pair
    assert all((s&t).bit_count()%2==0 for s in X for t in Z)
    assert all((x&t).bit_count()%2==0 for t in Z)
    assert all((z&s).bit_count()%2==0 for s in X)
    assert (x&z).bit_count()%2
    return dict(n=n,k=n-len(basis(X))-len(basis(Z)),X=X,Z=Z,x=x,z=z)

def sector(code,kind):
    opposite='Z' if kind=='X' else 'X'
    return code[opposite],code[opposite.lower()],code['n']

def quotient(checks,logical,n):
    # Label columns by the entire syndrome and target parity as bit zero.
    # Give pivot columns independent packed labels and retain the inverse map.
    d={}; unpack=[0]; shifts=[]
    for i in range(n):
        c=(logical>>i)&1
        for j,s in enumerate(checks): c |= ((s>>i)&1)<<(1+j)
        q=0
        while c:
            j=c.bit_length()-1
            if j not in d:
                a=len(unpack)
                d[j]=c,a
                unpack += [b^c for b in unpack]
                assert len(unpack)<=2**20, 'use stochastic branch for larger systems'
            v,t=d[j]; c^=v; q^=t
        shifts.append(q)
    assert len(unpack)==1<<(1+len(basis(checks)))
    order=np.argsort(unpack)
    assert all(unpack[a]^unpack[b]==1 for a,b in order.reshape(-1,2))
    return np.asarray(shifts),unpack,order

def uniformize(code,kind,beta,times,disorder=0.0,tail=2e-14):
    """Solve quotient master equation by a discrete chain with Poisson clock."""
    checks,logical,n=sector(code,kind)
    shifts,unpack,order=quotient(checks,logical,n)
    w=[1+disorder*math.cos((i+1)*math.sqrt(2)) for i in range(len(checks))]
    E=np.array([sum(v for i,v in enumerate(w) if a>>(i+1)&1) for a in unpack],dtype=float)
    j=np.arange(len(E))
    out=np.zeros_like(E,dtype=float)
    P=[]; rows=[]; cols=[]
    for h in np.unique(shifts):
        k=j^h
        acc=np.count_nonzero(shifts==h)/n/(1+np.exp(beta*(E[k]-E)))
        P.append(acc); rows.append(k); cols.append(j)
        out+=acc
    P.append(1-out); rows.append(j); cols.append(j)
    M=csr_matrix((np.concatenate(P),(np.concatenate(rows),np.concatenate(cols))),shape=(len(E),len(E)))
    invariant=np.exp(-beta*E)
    assert np.max(abs(M@invariant-invariant))<1e-12
    assert np.max(abs(np.asarray(M.sum(axis=0))-1))<1e-12
    K=int(poisson.isf(tail,n*max(times)))
    while poisson.sf(K,n*max(times))>tail: K+=1
    weights=poisson.pmf(np.arange(K+1)[:,None],n*np.asarray(times)[None,:])
    ans=np.zeros((len(times),len(E))); p0=np.zeros(len(E)); p0[0]=1
    # A short batch avoids a Python loop over all target times.
    for step in range(K+1):
        for i in np.flatnonzero(weights[step]):
            ans[i]+=weights[step,i]*p0
        if step!=K: p0=M@p0
    errors=np.max(abs(ans.sum(axis=1)-1))
    assert errors<5e-11,errors
    ans/=ans.sum(axis=1,keepdims=True)
    joint=ans[:,order].reshape(len(times),-1,2)
    exact=joint.max(axis=2).sum(axis=1)
    if beta==0:
        # Auxiliary direct Walsh transform for a chain at infinite temperature.
        h=np.zeros(len(E))
        np.add.at(h,shifts,1)
        def fw(a):
            a=a.copy()
            i=1
            while i<len(a):
                b=a.reshape(-1,i*2)
                x=b[:,:i].copy(); y=b[:,i:].copy()
                b[:,:i]=x+y; b[:,i:]=x-y
                i*=2
            return a
        lam=(fw(h)-n)/2
        for i,t in enumerate(times):
            assert np.max(abs(fw(np.exp(t*lam))/len(E)-ans[i]))<4e-11
    return dict(P_correct=exact.tolist(),states=len(E),max_mass_deviation=float(errors),poisson_cut=K,
                max_tail=float(poisson.sf(K,n*max(times))),ratio=float(np.max(E) if len(E) else 0))

def benchmark():
    times=[0,.02,.05,.1,.2,.5,1,2,5,10,20,40]
    data={'times':times,'L':2,'rows':[]}
    for model in ['ising','toric','haah']:
        c=code(model,2)
        for beta,eps in [(0,0),(1,0),(2,0),(2,.05),(3,0)]:
            r=dict(model=model,beta=beta,disorder=eps,n=c['n'],k=c['k'],x=hex(c['x']),z=hex(c['z']))
            for kind in ['X','Z']:
                r[kind]=uniformize(c,kind,beta,times,eps)
            r['Fe']=[x*z for x,z in zip(r['X']['P_correct'],r['Z']['P_correct'])]
            assert np.max(np.diff(r['Fe']))<1e-10
            if model=='ising':
                assert np.allclose(r['Z']['P_correct'],(1+np.exp(-8*np.array(times)))/2,atol=1e-10,rtol=0)
            print(model,beta,eps,*['%.8f'%r[k]['P_correct'][-1] for k in ('X','Z')],'Fe40=%.8f'%r['Fe'][-1],flush=True)
            data['rows'].append(r)
    (ROOT/'runs'/'thermal.json').write_text(json.dumps(data,indent=2)+'\n')

if __name__=='__main__': benchmark()
