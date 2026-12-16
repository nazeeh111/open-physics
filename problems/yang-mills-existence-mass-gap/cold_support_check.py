"""Exact finite controls for prefix gauges, energy powers and disk pairing."""
from fractions import Fraction as Q
from itertools import product

def mul(a,b):
    x,i=a
    y,j=b
    if not i or not j:
        return (x*y,max(i,j))
    if i==j:
        return (-x*y,0)
    return (x*y*(1 if (i,j) in ((1,2),(2,3),(3,1)) else -1),6-i-j)
def inv(a):
    return (a[0]*(-1 if a[1] else 1),a[1])
def total(l):
    t=(1,0)
    for x in l:
        t=mul(t,x)
    return t

def prefixes():
    tests=miss=0
    G=[(1,i) for i in range(4)]
    for R in range(1,6):
        for V,Z in product(product(G,repeat=R),G):
            U=[];bad=[]
            for j,v in enumerate(V):
                prefix=total(V[:j])
                U.append(total((inv(prefix),Z,prefix,v)))
                bad.append(mul(Z,v))
                assert total(U)==mul(total([Z]*(j+1)),total(V[:j+1]))
            expected=mul(total([Z]*R),total(V))
            miss+=total(bad)!=expected
            tests+=1
    return tests,miss

def sums():
    tests=0
    for t in range(1,24):
        U=lambda x,y:Q((8*x*x+17*y+t*x*y)%29,29)
        old=sum(U(x,y) for x,y in product(range(t),repeat=2))/(t*t)
        new=sum(U(x,y) for x,y in product(range(t+1),repeat=2))/(t+1)**2
        rim=sum(U(x,y) for x,y in product(range(t+1),repeat=2) if max(x,y)==t)/(2*t+1)
        assert new-old==Q(2*t+1,(t+1)**2)*(rim-old)
        shift=sum(U(x+1,y) for x,y in product(range(t),repeat=2))/(t*t)
        assert shift-old==sum(U(t,y)-U(0,y) for y in range(t))/(t*t)
        tests+=1
    return tests

def signs():
    checks=0
    for a,b,n in product(range(1,10),range(1,10),range(1,17)):
        lam=Q(1,2)**n
        cross=(1-lam)*a*b/(a*a+b*b)
        pp=lam+(1-lam)*b*b/(a*a+b*b)
        mm=lam+(1-lam)*a*a/(a*a+b*b)
        assert pp-Q(b,a)*cross==lam==mm-Q(a,b)*cross
        assert 1-lam>=max(Q(b,a),Q(a,b))*cross
        checks+=1
    return checks

def powers():
    n=0
    for R,p in product(range(1,25),range(1,17)):
        beta=(R*p)**8
        W=(R*p)**4*R
        assert Q(beta,W*R**2)==Q((R*p)**4,R**3)
        assert Q(R**2,W)<=1
        assert (R*p)**4>=R**3*(R*p)
        assert W*W*W>=beta
        n+=1
    return n

def labels():
    checks=miss=0
    for q in range(2,17):
        for a,w,y in product(range(q),repeat=3):
            # D_j supports argument x with central label j, U_w f(x)=f(S_w x).
            j=(-w)%q
            phase=-w*a
            shifted=-(w-y)*a
            assert (shifted-phase)%q==a*y%q
            assert (j*a-phase)%q==0
            miss+=(phase-w*a)%q!=0
            checks+=1
    return checks,miss

if __name__=='__main__':
    print("short direction prefix identities, conjugation omissions detected",*prefixes())
    print("exact difference and average rim identities",sums())
    print("opposite sign normalized eigenvectors",signs())
    print("Wilson scale substitutions",powers())
    print("disk character commutators, phase sign errors",*labels())
