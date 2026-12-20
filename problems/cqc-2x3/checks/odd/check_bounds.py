"""Exact majorant by finite differences, plus an endpoint sample.
Run with python3 -B check_bounds.py.
"""
from check37 import direct_coefficients,rows
from fractions import Fraction as F
from functools import cache
from itertools import product,combinations_with_replacement
from math import log,sqrt,fsum

@cache
def evaluation(s,t,x):
    return direct_coefficients(rows[-1],F(s),F(t),*map(F,x))
def polynomial(x,a,b):
    # Compute the coefficient of s^a t^b with all series variables fixed.
    z=evaluation(0,0,x)
    t=evaluation(0,1,x)
    s=evaluation(1,0,x)
    st=evaluation(1,1,x)
    if a==b==0:return z
    if a==0:return [u-v for u,v in zip(t,z)]
    if b==0:return [u-v for u,v in zip(s,z)]
    return [u-v-w+y for u,v,w,y in zip(st,s,t,z)]
def derivative_cost():
    penalty=0
    norm=[1,1,6,F(613,100)]
    weight=[a*b for a,b in product(norm,repeat=2)]*2+[0,0,40,40,0]
    for a,c in product(range(2),repeat=2):
        v=polynomial((0,0,0,0),a,c)
        dirs=[tuple(int(i==j) for j in range(4)) for i in range(4)]
        for i,j in combinations_with_replacement(range(4),2):
            u,w=[polynomial(dirs[h],a,c) for h in (i,j)]
            both=polynomial(tuple(x+y for x,y in zip(dirs[i],dirs[j])),a,c)
            for idx,(z,p,q,k) in enumerate(zip(v,u,w,both)):
                # At all arguments 1/2 each total-degree-two monomial has
                # summed absolute derivatives equal to its absolute coefficient.
                d2=(k+z-p-q)/(1+int(i==j))
                d1=(p-z-d2) if i==j else 0
                if idx in (32,33,36):assert d2==d1==0
                penalty+=(abs(d1)+abs(d2))*weight[idx]*F(1,16)**(a+c)
    assert penalty<F(31479163,10**6)
    print('Derivative majorant',float(penalty),'error',float(penalty/10**8))
def entropy(length):
    return fsum(-p*log(p) for p in [(1-length)/2,(1+length)/2] if p)
def endpoint():
    a=F(1,4)
    for lam in (F(1,10),F(1,10**3),F(1,10**7),F(1,10**12),F(0)):
        cond=[]
        for weight,u,v in ((F(1,3),1,0),(F(2,3),F(-1,2),F(3,8)),(F(0),0,0)):
            p=(1-lam)*weight+lam/3
            if p:cond.append((p,((1-lam)*weight*u+lam*a/3)/p,((1-lam)*weight*v+lam*a/3)/p))
        x=sum(p*u for p,u,v in cond)
        z=sum(p*v for p,u,v in cond)
        assert x==lam/4 and z==a
        var=sum(p*(u-x)**2 for p,u,v in cond)
        assert all(u*u+v*v<1 for p,u,v in cond) if lam else (var==F(1,2) and len(cond)==2)
        rhs=z*z*var/20000
        quantum=entropy(sqrt(x*x+z*z))-fsum(p*entropy(sqrt(u*u+v*v)) for p,u,v in cond)
        classical=entropy(x)-fsum(p*entropy(u) for p,u,v in cond)
        assert quantum-classical>rhs
        print('lambda',lam,'a^2',float(var),'G',quantum-classical,'rhs',float(rhs))
if __name__=='__main__':
    derivative_cost()
    endpoint()
