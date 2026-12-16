"""Exact circular Fourier determinant and cyclic transfer checks."""
from fractions import Fraction as Q
from itertools import product

def determinant(A):
    A=[row[:] for row in A]
    d=Q(1)
    for i,row in enumerate(A):
        assert row[i]>0
        d*=row[i]
        for j in range(i+1,len(A)):
            f=A[j][i]/row[i]
            for k in range(i,len(A)):
                A[j][k]-=f*row[k]
    return d

def spectra():
    checks=fail=0
    for R,u in product(range(1,17),(Q(2),Q(3,2),Q(8,7),Q(17,16),Q(101,100))):
        A=[[Q(0)]*R for _ in range(R)]
        for i in range(R):
            A[i][i]+=u+1/u
            A[i][(i+1)%R]-=1
            A[i][(i-1)%R]-=1
        rhs=(u**R)*(1-u**(-R))**2
        assert determinant(A)==rhs
        fail+=rhs!=u**R*(1-u**(-R))
        checks+=1
    return checks,fail

def matmul(A,B):
    return [[sum(u*v for u,v in zip(x,y)) for y in zip(*B)] for x in A]
def traced_power(A,r):
    P=A
    for i in range(r-1):
        P=matmul(P,A)
    return sum(row[i] for i,row in enumerate(P))

def binary(H,T,b):
    # Exact Z/2 Wilson model of periods (H,T), with identity-face weight b.
    # Product Haar and one-link kinetic normalization.
    words=tuple(product((0,1),repeat=H))
    P=[]
    for x in words:
        row=[]
        for y in words:
            v=0
            for h in words:
                v+=b**sum(x[i]^y[i]^h[i]^h[(i+1)%H]==0 for i in range(H))
            row.append(v)
        P.append(row)
    integral=Q(traced_power(P,T),4**(H*T))
    kinetic=Q(b+1,2)
    normalized=Q(traced_power(P,T), (2*(b+1))**(H*T))
    assert kinetic**(H*T)*normalized==integral
    return integral,normalized

def cycle():
    cases=fail=0
    for H,T,b in product(range(1,5),range(1,5),(2,3,7)):
        x,y=binary(H,T,b)
        w,_=binary(T,H,b)
        assert x==w
        fail+=x!=y
        cases+=1
    return cases,fail

def powers():
    checks=0
    for R,g in product(range(1,37),(2,4,8,16)):
        alpha=Q(1,g*g)
        r=alpha/R**2
        h=R*R*g*g
        beta=R**8*g**8
        assert (r*h==1 and r**4*beta==1)
        assert R**4*(r*r+Q(1,g**3*R**3)/R)==alpha**2+Q(1,g**3)
        checks+=1
    return checks

if __name__=="__main__":
    print("circular determinants and missing-factor failures",*spectra())
    print("binary axis exchanges and missing-normalization failures",*cycle())
    print("matched order-of-constants tests",powers())
