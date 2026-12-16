"""Exact ordered exponent increments and cold bridge error budgets."""
from fractions import Fraction as F
from itertools import product

def mul(a,b):
    w,x,y,z=a
    t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
def inv(a):
    return a[0],-a[1],-a[2],-a[3]
def prod(seq):
    z=(1,0,0,0)
    for a in seq:
        z=mul(z,a)
    return z
def pw(a,n):
    return prod([a]*n)
def rotary(A,L,links):
    R=len(links)
    def E(r):
        return prod([inv(pw(A,r)),pw(L,r)])
    Q=[prod(links[:r]) for r in range(R+1)]
    Y=[prod([inv(Q[r]),inv(E(r)),E(r+1),Q[r+1]]) for r in range(R)]
    assert prod(Y)==prod([E(R),Q[R]])
    assert all(prod(Y[:r])==mul(E(r),Q[r]) for r in range(R+1))
    if A==L: assert tuple(Y)==tuple(links)
    bad=[prod([inv(Q[r]),E(r+1),inv(E(r)),Q[r+1]]) for r in range(R)]
    return int(prod(bad)!=prod(Y))
def groups():
    elems=((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),
           (F(3,5),F(4,5),0,0),(F(3,5),0,F(4,5),0))
    rows=[rotary(A,L,tuple(elems[(j+i)%len(elems)] for j in range(n)))
          for A,L,n,i in product(elems,elems,range(1,7),range(3))]
    assert sum(rows)>0
    return len(rows),sum(rows)
def budgets():
    count=0
    for x in range(2,59):
        for R in (1,x,x*x,x**3):
            beta=x**24
            J=x**8
            s=x**12
            m=s*R
            assert J**3==beta
            assert J**2<=beta and x**20//R<=beta
            assert R**4<=s
            v=F(R**4,s)+F(R**3,x**9)
            improved=F(R**4,s)
            assert F(m,s)+F(m,x**9*R)==v*F(s,R**3)
            assert F(m,s)==improved*F(s,R**3)
            assert F(beta,m*R)==F(s,R**2)
            assert F(m,R**3)==F(s,R**2)
            count+=1
    return count
def pieces():
    n=0
    for a,b,v in product(range(1,12),range(1,12),range(1,20)):
        tiny=F(1,1000*v)
        coupling=tiny*F(a*b,a*a+b*b)
        d1=1-tiny+F(b,a)*coupling
        d2=1-tiny+F(a,b)*coupling
        assert d1<=1 and d2<=1
        assert a*d1-b*coupling==a*(1-tiny)
        assert b*d2-a*coupling==b*(1-tiny)
        assert coupling<=tiny
        n+=1
    return n
if __name__=='__main__':
    print('shared endpoint words and reversed increment failures',groups())
    print('bridge and pressure budgets',budgets())
    print('separate signed piece identities',pieces())
