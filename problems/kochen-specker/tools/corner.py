"""One 18-ray graph. A sign proof after splitting the ratio -a/(b t^2) at 1.

Compute every coefficient from the required edges. No symbolic library,
branch choices based on floating values, or upstream charts are needed.
"""
from collections import Counter
from math import comb
import itertools
if not __debug__:raise SystemExit("Enable assertions.")

# Polynomials in a,b,t,f, using literal exponent tuples.
zero=(0,0,0,0)
unit={zero:1}
def times(x,y):
    z=Counter()
    for (i,j,k,h),v in x.items():
        for (r,s,t,u),w in y.items():z[i+r,j+s,k+t,h+u]+=v*w
    return {m:c for m,c in z.items() if c}
def add(x,y,scalar=1):
    z=Counter(x)
    for m,c in y.items():z[m]+=scalar*c
    return {m:c for m,c in z.items() if c}
def dot(x,y):
    q={}
    for v,w in zip(x,y):q=add(q,times(v,w))
    return q
def cross(x,y):
    return [add(times(x[i-2],y[i-1]),times(y[i-2],x[i-1]),-1) for i in range(3)]
def split(p,side):
    # In the opposite-sign region set a=-b*t^2*x.
    # x=1+h or x=1/(1+h); clear denominators by a positive factor.
    q=Counter()
    degree=max(m[0] for m in p)
    for (i,j,k,l),c in p.items():
        assert not l
        d=i if side==1 else degree-i
        for u in range(d+1):q[u,j+i,k+2*i]+=c*(-1)**i*comb(d,u)
    return {m:c for m,c in q.items() if c}
def check(g):
    def variable(i):return {tuple(int(j==i) for j in range(4)):1}
    a,b,t,f=map(variable,range(4))
    # Force the two seed axes and four neighbours. Coordinate chart
    # exceptions (including the missing y-axis) are handled in CORNER.md.
    assert len(g)==18
    assert all(i in g[j] for i,j in ((17,14),(0,17),(3,17),(14,16),(14,15),(16,15)))
    V={17:[{},{},unit],14:[unit,{},{}],0:[unit,a,{}],3:[unit,b,{}],
       16:[{},t,unit],15:[{},unit,add({},t,-1)]}
    def normal(v,i,j):
        assert v not in V and i!=j and v in g[i]&g[j]
        V[v]=cross(V[i],V[j])
    normal(1,0,16)
    normal(2,0,1)
    normal(4,3,15)
    normal(5,3,4)
    normal(8,5,16)
    normal(13,2,5)
    normal(10,2,15)
    assert {5,6,16}<=g[8]
    V[6]=[add(x,times(y,f)) for x,y in zip(V[5],V[16])]
    normal(7,8,6)
    normal(9,10,7)
    normal(12,6,13)
    normal(11,12,13)
    assert set(V)==set(range(18)) and 9 in g[11]
    for i,j in itertools.combinations(range(18),2):
        if i in g[j] and (i,j)!=(9,11):assert not dot(V[i],V[j])
    p=dot(V[9],V[11])
    # 4 A (A f^2 + B f + C) = (2 A f + B)^2 + (4 A C - B^2).
    r=[{}, {}, {}]
    for (i,j,k,l),c in p.items():
        assert 0<=l<=2
        r[l][i,j,k,0]=c
    C,B,A=r
    D=add({},times(A,C),4)
    D=add(D,times(B,B),-1)
    assert max(m[0] for m in D)==12 and D[zero]==4 and all(v>0 and not ((i+j)%2 or k%2 or l) for (i,j,k,l),v in D.items())
    print('Final dot product',len(p),'terms. Negative discriminant polynomial',len(D),'terms.')
    for side in (1,-1):
        R=split(D,side)
        assert min(R.values())>0 and R[0,0,0]==4
        assert all(j%2==k%2==0 for i,j,k in R)
        print('Ratio chart',side,'positive coefficients',len(R),'constant',R[0,0,0])
