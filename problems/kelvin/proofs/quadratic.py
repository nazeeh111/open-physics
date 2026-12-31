"""All-period, nonlinear local minimality certificate for the quadratic fan space.

No external solver, nonstandard packages or floating point eigenvalues enter any decision.
Run without -O. The related proof states the analytic estimates and model restrictions.
"""
from equilibrium import *
from itertools import combinations_with_replacement as pairs
BASE=F(38,25)
EPSH=F(1,10000)
def positive(B):
    # At each step, round Schur entries up by <1 and subtract (n-k-1)I,
    # preserving a lower bound in Loewner order.
    low=None;n=len(B)
    for k in range(n):
        v=B[k];z=v[k]
        assert z>0,('nonpositive protected pivot',k,z)
        low=z if low is None else min(low,z)
        for i in range(k+1,n):
            a=v[i];w=B[i]
            w[i]-=n-k-1
            for j in range(i,n):
                w[j]-=a*v[j]//z
    return low
def translations(m,ids):
    return [[i for i,j in enumerate(ids) if len(m.nodes[m.labels[j][0]][0])==3 and m.labels[j][1]==d] for d in range(3)]
def trace_forms(m):
    seed=json.loads((ROOT/'proofs/transfer.json').read_text())
    R={}
    for k,L in zip(sorted(m.faces),seed,strict=True):
        ids=m.byface[k]; T=translations(m,ids)
        assert all(len(r)==len(T[0]) and len(r) in (5,6) for r in T)
        anchors={i:r[0] for r in T for i in r}
        keep=[i for i in range(len(ids)) if anchors.get(i)!=i]
        def diff(i):
            t={ids[i]:1}
            if i in anchors:t[ids[anchors[i]]]=-1
            return t
        M=defaultdict(int)
        for (i,j),v in zip(pairs(keep,2),L,strict=True):
            assert type(v)==int
            for a,b in product(diff(i).items(),diff(j).items()):
                u,w=a;t,s=b
                M[u,t]+=w*s*v
                if i!=j:M[t,u]+=w*s*v
        R[k]=M
    return R
def verify_cells(m,Z,pr):
    R=trace_forms(m)
    H=10**21
    for i,x in enumerate(O):
        ids=m.bycell[i]; local={j:t for t,j in enumerate(ids)};n=len(ids)
        P=BASE+pr*(i<2)
        fans=[tag for tag in m.tri if tag[0]==x]
        assert len(fans) in (60,72)
        shapes={t:m.inverse_shape(t) for t in fans}
        den=lcm(*(v.denominator for T in shapes.values() for L in T for v in L.values()))
        D=H*den**2
        M=[[0]*n for _ in range(n)];B=[0]*n
        for tag,T in shapes.items():
            h,g,rev=m.images[tag]; r,s,ind=g
            a,V,G,W,U,K,nq=Z[h]
            pm=1-2*rev
            Vmap=[]
            for j in signmap(g,rev):
                for d in range(3):
                    e=r.index(d)
                    Y=[(local[l],int(c*den)*s[e]) for l,c in T[3*j+e].items()]
                    assert sum(abs(c) for _,c in Y)<=4*den
                    Vmap.append(Y)
            for a,Y in enumerate(Vmap):
                for l,c in Y:B[l]+=F(pm*c,den)*W[a]
                for b,Zb in enumerate(Vmap):
                    v=round((U[a][b]/2-pm*P*K[a][b])*H)
                    if v:
                        for l,c in Y:
                            row=M[l];k=v*c
                            for t,y in Zb:row[t]+=k*y
        for k in {facekey(t) for t in fans}:
            s=(1 if k[0]==x else -1)*(D//10**11)
            for (l,t),v in R[k].items():M[local[l]][local[t]]+=s*v
        # Exact volume gradients, with one final rounding for each matrix entry.
        assert max(map(abs,B))<865
        for a,b in pairs(range(n),2):
            assert M[a][b]==M[b][a]
            M[a][b]+=round(B[a]*B[b]*D)
        for t in translations(m,ids):
            for a,b in pairs(t,2):M[a][b]+=D
        # 72 * 18^2 * 4^2 * (1/H+1e-31) + 1/D < 1e-15 per entry.
        # Reserve 1e-11 in operator norm, more than n times that bound.
        assert n<=230 and F(72*18**2*16*2+1,H)<F(1,10**15)
        for a in range(n):M[a][a]-=int((EPSH+F(1,10**11))*D)
        low=positive(M)
        print('cell',i,'dimension',n,'protected pivot >',max(0,low*10**6//D-1),'millionths',flush=True)
def verify_symmetric(m,z,pr,Z):
    A,V,R,B,H=symmetric(m,Z,pr)
    assert V==2 and 0<pr<F(1,5)
    T=equivariant_map(m)
    assert len(T)==652
    # Check basis normalization and absence of a net translational component.
    for u in translations(m,range(len(m.labels))):
        assert all(sum(T[j][l] for j in u)==0 for l in range(13))
    for h,(Y,P) in m.nodes.items():
        for k,e in enumerate(m.invariants):
            assert tuple(sum(T[m.lookup[h,j]][k]*b[d] for j,b in enumerate(Y)) for d in range(3))==e.get(h,ZERO)
    for Y in m.I:
        for v in Y:
            assert all(abs(u)<=3 for u in v.values())
    gram=[[dot(x,y) for y in zip(*T)] for x in zip(*T)]
    S=10**17
    positive([[round(q*S)-int(i==j)*(S//100+13) for j,q in enumerate(v)] for i,v in enumerate(gram)])
    assert any(b*b>g[i]/400 for i,(b,g) in enumerate(zip(B,gram)))
    grad_err=F(276*18*3,10**31)
    assert all(abs(t)+grad_err<F(1,10**26) for t in R),('stationarity check',max(map(abs,R)))
    LB=(A/4-F(1,10**18))*10**16
    UB=(A/4+F(1,10**18))*10**16
    assert LB>52883708137668720 and UB<52883708137668820
    print('rational center V12 sum 2, projected gradient components below 1e-26')
    print('enclosed full area (units 1e-16)',LB//1,-((-UB)//1))
    for tag in m.reps:
        X=m.positions(tag,z)
        q,P,u,v,J=raw(X)
        for w in (u,v):
            assert bern_bound(pair(w,w),2)[1]<q*q
        assert bern_bound(pair(P,P),4)[1]<q*q
def verify():
    if not __debug__:raise RuntimeError('Run without -O')
    m=Model();m.check()
    z=list(map(F,json.loads((ROOT/'proofs/stationary.json').read_text())))
    pr=z.pop()
    assert len(z)==13
    Z=data(m,z,True)
    verify_symmetric(m,z,pr,Z)
    verify_cells(m,Z,pr)
    print('All eight lower bounds pass. Scope: quadratic fan chart, fixed lattice on any cover.')
if __name__=='__main__':verify()
