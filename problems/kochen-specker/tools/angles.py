"""Integer cap proof of the 4- and 5-step angle barriers. No solver or floats."""
from math import isqrt
from itertools import combinations,combinations_with_replacement
from functools import lru_cache
if not __debug__:raise SystemExit("Assertions required.")
S=10**10
SQ=S*S
def up(n):
    assert n>=0
    return 1+isqrt(n-1) if n else 0
@lru_cache(None)
def cone(x,y):
    # Lower bound on a dot product through a common unit vector.
    assert 0<=x<=S and 0<=y<=S
    return (x*y-up((SQ-x*x)*(SQ-y*y)))//S
@lru_cache(None)
def cap(a,t):
    # a bounds the parent dot from below, t bounds the sum of the
    # two dot products with a comparison point from below.
    if t*t*(2*S-a)>=4*S**3:
        return isqrt((t*t-2*SQ)//2)
    v=t*isqrt(S*a)-up(((S-a)*S*(2*SQ+2*a*S-t*t)+1)//2)
    return v//(S+a)
@lru_cache(None)
def limit(a,c):
    if a+c<S:return up(8*SQ)
    return up(8*a*(S-c))+up(8*c*(S-a))
def final(G):
    n=len(G)
    assert all(0<x<=S for v in G for x in v)
    m=10*S
    for (i,j),(k,h) in combinations_with_replacement(combinations(range(n),2),2):
        a,c=G[i][j],G[k][h]
        if i==k and j==h:
            assert 3*a>S
            continue
        total=G[i][k]+G[i][h]+G[j][k]+G[j][h]
        margin=total-limit(a,c)
        assert margin>0,(i,j,k,h,margin,G)
        if margin<m:m=margin
    return m

def four(a=5773*S//10000,q=72):
    # A,B original. C derived from A,B. Either D has the same parents,
    # or (interchanging the two seeds if needed) D is derived from A,C.
    def cell(i):return a+i*(S-a)//q, a+((i+1)*(S-a)+q-1)//q
    def mid(x,u):
        # minimum of (z+a/z)/sqrt(2+2a), z in [x,u]
        if x*x<=a*S<=u*u:return isqrt(2*a*SQ//(S+a))
        t=u if u*u<a*S else x
        return S*(t*t+a*S)//(t*up(2*(S+a)*S))
    margin=10*S;count=0
    for i,j in combinations_with_replacement(range(q),2):
        x,u=cell(i);y,v=cell(j)
        b=a*S//u
        for same in (True,False):
            if same:
                c=a*S//v
                d=max(cone(mid(x,u),mid(y,v)),cone(x,y),cone(b,c))
            else:
                d=x*S//v
                c=(a*(2*SQ-v*v)-v*up((SQ-a*a)*(SQ-y*y)))//(v*S)
            G=((S,a,x,y),(a,S,b,c),(x,b,S,d),(y,c,d,S))
            margin=min(margin,final(G));count+=1
    print('Four steps, threshold',a,'/',S,'cells',count,'minimum strict sum margin',margin,'/',S,flush=True)
def five(a=7*S//10,q=16):
    # For each split parameter u in [r/q,(r+1)/q],
    # s=1-u*(1-alpha), t=alpha/s, where alpha is the actual parent dot.
    def walk(G):
        n=len(G)
        if n==5:return 1,final(G)
        total=0;low=10*S
        for i,j in combinations(range(n),2):
            v=G[i][j]
            assert 0<v<=S
            for r in range(q):
                x=S-((r+1)*(S-v)+q-1)//q
                y=q*v*S//(q*S-r*(S-v))
                row=[S]*(n+1);row[i]=x;row[j]=y
                for k in range(n):
                    if k!=i and k!=j:
                        b,c=G[k][i],G[k][j]
                        row[k]=max(cap(v,b+c),cone(b,x),cone(c,y))
                        assert row[k]>0
                m,r0=walk([w+[row[h]] for h,w in enumerate(G)]+[row])
                total+=m;low=min(low,r0)
        return total,low
    count,margin=walk([[S,a],[a,S]])
    assert count==18*q**3
    print('Five steps, threshold',a,'/',S,'cells',count,'minimum strict sum margin',margin,'/',S,flush=True)
if __name__=='__main__':four();five()
