"""Necessary tests for an order-four transversal unitary.
Everything here is rational; only two Hamming weights are needed.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement,product
from collections import Counter
from math import comb
from functools import cache
def kernel(A,n):
    # Solve homogeneous equations on n columns by ordinary pivoting.
    R={}
    for v in A:
        u=list(map(Q,v))
        for k,w in R.items():
            if u[k]:u=[a-u[k]*b for a,b in zip(u,w)]
        if any(u):
            k=next(i for i,a in enumerate(u)if a)
            R[k]=[v/u[k]for v in u]
    ans=[]
    for j in range(n):
        if j in R:continue
        w=[Q(i==j)for i in range(n)]
        for k in reversed(R):w[k]=-sum(x*y for x,y in zip(w,R[k]))
        ans.append(w)
    return ans
def moment(r,a,w):
    # Mean of the product of a signs at fixed weight w among r bits.
    return Q(sum((-1)**j*comb(w,j)*comb(r-w,a-j) for j in range(a+1)),comb(r,a))
def marks(r,s,h):
    return [(a,b) for a in range(min(r,h)+1) for b in range(min(s,h-a)+1)]
def distribution(r,s,grid,h):
    return [[moment(r,a,i)*moment(s,b,j) for i,j in grid] for a,b in marks(r,s,h)]
@cache
def layer(r,s,c,k):
    grid=[(i,j)for i in range(r+1)for j in range(s+1)if (i+2*j)%4==c]
    if k>1:
        while grid:
            # A layer indicator in the quadratic row span vanishes on
            # a k-dimensional eigenspace if that layer has rank < k.
            K=kernel(distribution(r,s,grid,2),len(grid))
            new=[p for t,p in enumerate(grid)if comb(r,p[0])*comb(s,p[1])*2**(7-r-s)>=k or any(v[t]for v in K)]
            if grid==new:break
            grid=new
    return grid
def size(r,s,L):return sum(comb(r,i)*comb(s,j) for i,j in L)*2**(7-r-s)
@cache
def stronger(r,s,c):
    # Every orbit of strings with a degree-two singleton indicator
    # is deleted when the logical eigenspace has dimension at least two.
    L=layer(r,s,c,2)
    a=(1<<r)-1;b=((1<<s)-1)<<r
    f=lambda x:((x&a).bit_count(),(x&b).bit_count())
    while L:
        words=[x for x in range(128) if f(x) in L]
        K=kernel([[int(x&h==h)for x in words]for h in range(128)if h.bit_count()<=2],len(words))
        struck={f(x) for j,x in enumerate(words) if all(not v[j]for v in K)}
        if not struck:break
        L=[p for p in L if p not in struck]
    return L
def minimum(r,s,b,L):
    X=[(c,t)for c in L for t in L[c]]
    n=len(X);k=Counter(b)
    cols=distribution(r,s,[t for c,t in X],3)
    eq=[]
    for v in distribution(r,s,[t for c,t in X],2):
        for d in sorted(k)[1:]:
            eq.append([x*((c==d)-(c==b[0]))for (c,t),x in zip(X,v)])
    H=kernel(eq,n)
    mass=lambda t:sum(u for u,(c,j)in zip(t,X)if c==b[0])
    p=next((x for x in H if mass(x)),None)
    if p is None:return
    h=[v/mass(p)for v in p]
    O=[comb(r,i)*comb(s,j)*[0,5,1,3][i+j] for i,j in marks(r,s,3)[1:]]
    def image(w):
        return [sum(y*z*k[c]for (c,j),y,z in zip(X,t,w))/3 for t in cols[1:]]
    def dot(x,y):return sum(a*c*d for a,c,d in zip(O,x,y))
    def project(v,t):
        u=dot(v,t)/dot(t,t)
        return [x-u*y for x,y in zip(v,t)]
    G=[];y=image(h)
    for z in H:
        x=image([a-mass(z)*c for a,c in zip(z,h)])
        for g in G:x=project(x,g)
        if any(x):
            G.append(x);y=project(y,x)
    return dot(y,y)
def screen(r,s,b):
    k=Counter(b);u=7-r-s
    if r==4 and len({j%2 for j in b})==1:return 'square'
    g=[8+2*u,r,2*s,r]
    for j in range(4):
        if size(r,s,layer(r,s,j,1))<sum(g[(j-v)%4]for v in b):return 'band'
    L={c:stronger(r,s,c) if k[c]>1 else layer(r,s,c,1) for c in sorted(k)}
    for c,W in L.items():
        if size(r,s,W)<g[0]*k[c]:return 'short'
        if not any(0<i<r for i,j in W):return 'within'
        if s>1 and not any(0<j<s for i,j in W):return 'within'
        points=[(1,i,j)if s else(1,i)for i,j in W]
        if kernel(points,len(points[0])):return 'affine'
    q=minimum(r,s,b,L)
    if q is None:return 'moments'
    if q>1:return 'simplex'
    return q
def reps():
    for r in range(4,8):
        for s in range(8-r):
            for b in combinations_with_replacement(range(4),3):
                if b[0]==b[-1]:continue
                orbit=[]
                for flip in (0,1):
                    for plus in ((0,2)if s else(0,)):
                        orbit.append(tuple(sorted(((r-x if flip else x)+plus)%4 for x in b)))
                if b==min(orbit):yield r,s,b
def run():
    C=Counter();rem=[]
    for r,s,b in reps():
        f=screen(r,s,b)
        if isinstance(f,str):C[f]+=1
        else:
            print(r,s,b,str(f),flush=True)
            rem.append((r,s,b))
    print(dict(C),'survive',len(rem),'of',sum(C.values())+len(rem),flush=True)
    return rem
if __name__=='__main__':run()
