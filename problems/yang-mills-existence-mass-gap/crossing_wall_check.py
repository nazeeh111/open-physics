"""Exact pressure algebra and finite transverse heat controls."""
from fractions import Fraction as F
from itertools import product
from math import sqrt

# F(x,t) separately convex, symmetric, F(1,1)=0. Use a symmetric
# polynomial plus a sloped term to test elimination of g(x).
count=strict=0
for P,R,M,l,d in product((8,12,16,20,24),(1,2,5),(2,3,4,6,8),range(3,13),(1,2)):
    b=2*l
    if b>P or b<M or d*2>=l:continue
    q,x=F(M,P),F(b,P)
    # log Z(t,x) normalized by V. The linear pressure C t x cancels.
    def ZZ(t,x):return R*(1+t+x)+1/(1+t)+1/(1+x)
    def g(x):return F(R)
    def W(t,x):return ZZ(t,x)-t*g(x)
    def phi(t):return W(t,F(1))
    lhs=W(q,x)-W(F(1),x)
    rhs=phi(q)-phi(x)+W(x,q)-x*W(F(1),q)
    assert lhs<=rhs
    # Rectangle cancellation of the short-spatial log trace.
    old=(phi(x)-phi(F(1)))+lhs+2*W(F(2*d,P),q)-W(x,q)
    new=phi(q)-phi(F(1))+2*W(F(2*d,P),q)-x*W(F(1),q)
    assert old<=new
    if old<new:strict+=1
    m=P//(2*l)
    assert F(P,m*l)<=4
    count+=1
print(count,"rectangle comparisons,",strict,"strict, including retained denominators")

def mm(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(a)))
            for j in range(len(a))] for i in range(len(a))]
def eye(d):
    return [[F(i==j) for j in range(d)] for i in range(d)]
def power(a,k):
    out=eye(len(a))
    for _ in range(k):out=mm(out,a)
    return out
def trace(a):
    return sum(row[i] for i,row in enumerate(a))
def hs2(a):
    return sum(x*x for row in a for x in row)

count=0
for n,r,d,b in product((2,3,4,5),(F(1,3),F(3,4)),(1,2,4),(0,1,3)):
    # Translation invariant Markov heat T=r I+(1-r)Π_const.
    T=[[r*F(i==j)+(1-r)/n for j in range(n)] for i in range(n)]
    K=power(T,d); K2=power(T,2*d); Ab=power(T,b)
    total=F(0)
    for i,j in product(range(n),repeat=2):
        # Deterministic endpoint observations give rank-one kernels.
        B=[[K[u][i]*Ab[i][j]*K[j][v] for v in range(n)] for u in range(n)]
        assert hs2(B)==K2[i][i]*K2[j][j]*Ab[i][j]**2
        total+=K2[i][i]*Ab[i][j] # equal return elements
    assert total==trace(K2)<trace(K)**2
    count+=1
print(count,"sharp deterministic endpoint sums, including diagonal measures")

# Equal-width walls with a nonconstant return element.
# Rank-one perturbations of the ground projection by a second mode.
count=0
for r,d,b in product((F(1,12),F(1,8),F(1,6)),(1,2,3),(0,1,2,4)):
    n=3; p=[F(1,3),F(2,3),F(2,3)]; q=[F(2,3),F(-2,3),F(1,3)]
    assert sum(x*y for x,y in zip(p,q))==0
    T=[[p[i]*p[j]+r*q[i]*q[j] for j in range(n)] for i in range(n)]
    assert min(min(row) for row in T)>0
    K2=power(T,2*d); Ab=power(T,b)
    f=[sqrt(K2[i][i]) for i in range(n)]
    total=sum(f[i]*Ab[i][j]*f[j] for i,j in product(range(n),repeat=2))
    assert total<=float(trace(K2))+1.e-12
    if b==0:assert abs(total-float(trace(K2)))<1.e-12
    count+=1
print(count,"floating-point nonconstant return and diagonal comparisons")
