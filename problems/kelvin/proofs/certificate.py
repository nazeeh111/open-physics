"""Recover an algebraic, exactly matching Gram certificate from a rounded seed.

Run with Python 3.10+ without -O. No numerical solver or network access is used.
"""
from exact import *
import json,os,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
SEED=ROOT/'proofs'/'seed.json'
PARTS=9
def variables(i):
    return list(range(4*len(sites(i))))
def quotient(i):
    """Integer/rational rows annihilating constant slopes and affine intercepts.
    A row's first coordinate in the returned mapping is its unique free variable.
    """
    c=sites(i)
    for tri in combinations(range(1,len(c)),3):
        mat=inv([c[t][1] for t in tri])
        if mat is not None:break
    Q={}
    for t,(_,n) in enumerate(c[1:],1):
        for d in range(3):
            Q[4*t+d]={4*t+d:1,d:-1}
        if t in tri:continue
        b={4*t+3:1}
        for j,x in zip(tri,zip(*mat)):
            z=-dot(n,x)
            if z:b[4*j+3]=z
        if sum(b.values()):b[3]=-sum(b.values())
        assert sum(b.values())==0
        assert all(sum(v*c[k//4][1][l] for k,v in b.items())==0 for l in range(3))
        Q[4*t+3]=b
    assert len(Q)==4*len(c)-7
    return Q
def monom(i,a,b):
    x,r=sites(i)[a//4];y,t=sites(i)[b//4]
    return x,a%4,y,b%4,sub(t,r)
@lru_cache(None)
def orbit(key):
    x,u,y,v,d=key
    image=[]
    for p,s,a in GROUP:
        r=tuple(s[k]*d[p[k]] for k in range(3))
        j=3 if u==3 else p.index(u)
        k=3 if v==3 else p.index(v)
        z=(s+(1,))[j]*(s+(1,))[k]
        image.append(((a[x],j,a[y],k,r),z))
        image.append(((a[y],k,a[x],j,tuple(-q for q in r)),z))
    t=min(k for k,z in image)
    w=set(z for k,z in image if k==t)
    return t,sum(w) # both signs means orbit sum zero
def maps():
    rows={}
    maps={}
    cols=[]
    for i in REP:
        mult=2 if i==0 else 6
        M={}
        for a,b in product(variables(i),repeat=2):
            key,s=orbit(monom(i,a,b))
            if s:M[a,b]=(rows.setdefault(key,len(rows)),mult*s)
        maps[i]=M
        Q=quotient(i)
        for j,k in combinations_with_diag(Q):
            col=defaultdict(int)
            for a,x in Q[j].items():
                for b,y in Q[k].items():
                    if (a,b) in M:
                        r,z=M[a,b]
                        col[r]+=x*y*z*(1 if j==k else 2)
            cols.append({k:v for k,v in col.items() if v})
    return rows,maps,cols
def combinations_with_diag(items):
    return ((a,b) for a in items for b in items if a<=b)
def zeros(n):return [[0]*PARTS for _ in range(n)]
def axpy(a,x,y):
    if a:
        for b,v in enumerate(x):
            if v:y[b]+=a*v
def target(H,M,n):
    R=zeros(n)
    for i in REP:
        for ab,V in H[i].items():
            if ab in M[i]:
                r,z=M[i][ab]
                axpy(z*(1 if ab[0]==ab[1] else 2),V,R[r])
    return R
def apply(A,X,n):
    R=zeros(n)
    for c,x in zip(A,X,strict=True):
        for k,z in c.items():axpy(z,x,R[k])
    return R
def correct(A,x,R):
    """Column elimination over Q with 9 simultaneous right sides."""
    n=len(R)
    assert len(A)==len(x)
    y=[[F(a)-b for a,b in zip(z,v)] for z,v in zip(R,apply(A,x,n))]
    piv={}
    for j in sorted(range(len(A)),key=lambda i:len(A[i])):
        c=A[j].copy(); change={j:1}
        while c:
            p=min(c)
            if not c[p]:
                del c[p]; continue
            if p not in piv:
                t=F(1,c[p])
                piv[p]=({k:v*t for k,v in c.items() if v},{k:v*t for k,v in change.items() if v})
                break
            v=-c[p]; col,upd=piv[p]
            incr(c,col,v);incr(change,upd,v)
    for k in range(n):
        if k not in piv:
            assert not any(y[k]), ('inconsistent coefficient',k,y[k])
            continue
        c,upd=piv[k]; z=y[k][:]
        for a,v in c.items():axpy(-v,z,y[a])
        for a,v in upd.items():axpy(v,z,x[a])
    assert not any(any(a) for a in y)
    assert R==apply(A,x,n)
    return len(piv)
def intervals():
    q=10**32
    r=125992104989487316476721060727822
    assert r**3<2*q**3<(r+1)**3
    return [(F(a*r**j,q**(j+1)),F(b*(r+1)**j,q**(j+1))) for a,b in
            [(q,q)]+[(isqrt(m*q*q),isqrt(m*q*q)+1) for m in [5,6]] for j in range(3)]
BOX=intervals()
def enclose(v):
    lo=sum(x*a for x,a in zip(v,[b[int(x<0)] for b,x in zip(BOX,v)]))
    hi=sum(x*a for x,a in zip(v,[b[int(x>0)] for b,x in zip(BOX,v)]))
    return lo,hi
def bareiss(B):
    """All leading determinants strictly positive via fraction-free elimination."""
    d=1
    for k,row in enumerate(B):
        p=row[k]
        assert p>0,('nonpositive leading determinant',k)
        for j in range(k+1,len(B)):
            for i in range(j,len(B)):
                q,r=divmod(B[j][i]*p-row[j]*row[i],d)
                assert not r
                B[j][i]=q
        d=p
    return d
def positive(v,n,margin):
    # M/q approximates C from below entry by entry with error <= 2/q.
    # Subtracting 2n I/q protects its quadratic form, including negative entries.
    q=10**14
    M=[[0]*n for _ in range(n)]
    for a,b in combinations_with_diag(range(n)):
        lo,hi=enclose(next(v))
        z=int((q*lo)//1)
        assert z<=lo*q<=hi*q<=z+2
        M[a][b]=z if a!=b else z-2*n-margin*q
        assert M[a][b].denominator==1
        M[a][b]=int(M[a][b])
    return bareiss(M).bit_length()
def check(path=SEED,margin=F(1,100000)):
    assert __debug__
    data=json.loads(Path(path).read_text())
    assert type(data)==list and all(type(y) is int for y in data)
    X=[[F(y,10**12)]+[0]*8 for y in data]
    H,P,E=augmented()
    print('exact cells, transversality and omitted images checked',flush=True)
    rows,M,A=maps()
    R=target(H,M,len(rows))
    rank=correct(A,X,R)
    print('coefficients match exactly:',len(rows),'orbits, rank',rank,'with',len(A),'columns',flush=True)
    v=iter(X)
    for i in REP:
        n=len(quotient(i))
        size=positive(v,n,margin)
        print('positive above',margin,'on',n,'variables. Last determinant has',size,'bits.',flush=True)
    assert next(v,None)==None
    return X
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Do not disable assertions")
    check()
