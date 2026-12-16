"""Exact controls of the two-label estimates and the finite moment choice."""
from fractions import Fraction as Q
from math import comb, factorial, isqrt

def mul(X,Y):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*Y)] for row in X]

def add(X,Y,f=1):
    return [[x+f*y for x,y in zip(r,s)] for r,s in zip(X,Y)]

def tr(X):
    return sum(X[i][i] for i in range(len(X)))

def adj(X):
    return list(zip(*X))

def power(X,n):
    if n==1:
        return X
    y=power(X,n//2)
    return mul(mul(y,y),X) if n%2 else mul(y,y)

def lower_sqrt(x):
    n=10**16
    y=Q(isqrt((x.numerator*n*n)//x.denominator),n)
    assert y*y<=x
    return y

count=skew=err=wrong=0
for u in (Q(1,3),Q(1,10),Q(1,1000),Q(1,10**6)):
    for g in (2,3):
        J=[[Q(1) if i==j else u for j in range(g)] for i in range(g)]
        JJ=power(J,2)
        Z=tr(power(J,4))
        for mask in range(2**g):
            # Mark at one endpoint or the other, chosen per row.
            B=[[[J[i][j] if (i if (mask>>i)&1 else j)==a else Q(0)
                 for j in range(g)] for i in range(g)] for a in range(g)]
            C=[mul(adj(b),b) for b in B]
            S=C[0]
            for c in C[1:]:
                S=add(S,c)
            E=add(JJ,S,-1)
            p=[tr(mul(b,power(J,3)))/Z for b in B]
            r=[tr(mul(power(b,2),JJ))/Z for b in B]
            eps=2*(1-sum(r))
            assert sum(p)==1 and min(r)>=0
            assert tr(power(E,2))<=tr(mul(E,JJ))<=Z*eps
            assert sum(tr(mul(c,d)) for i,c in enumerate(C)
                       for j,d in enumerate(C) if i!=j)<=Z*eps
            assert all(tr(power(c,2))<=Z*p[i] for i,c in enumerate(C))
            skew+=int(any(b!=list(map(list,adj(b))) for b in B))
            err+=int(E[0][0]*E[1][1]<E[1][0]*E[0][1])
            for k in (2,3,5,11):
                value=tr(power(J,4*k))/Z**k
                # Deliberately omit both perturbations of the operator
                # norm, then check the stated bound with lower-rounded α.
                pmax=max(p)
                wrong+=int(value>pmax**(k-1)*(1+16*k*k*eps))
                assert value<=pmax**(k-1)+16*k*k*eps*(
                    lower_sqrt(pmax)+2*lower_sqrt(eps))**(2*k-2)
                count+=1
print("power comparisons, asymmetric readings, indefinite mismatches",count,skew,err)
print("failure of unperturbed operator norm replacement",wrong)
assert skew and err and wrong

# A high-power change is quadratic in the exponent even in dimension 2.
for k in range(2,800):
    assert comb(4*k,2)-k*comb(4,2)==8*k*(k-1)
    assert comb(4,2)-comb(3,2)==3
print("sharpness coefficients",798)

def monomials(g):
    r=g+1
    c=[1]+[0]*r
    for j in range(1,r+1):
        for _ in range(g):
            for m in range(j,r+1):
                c[m]+=c[m-j]
    return c[r]

# Use upper constants obtained by bounding log 3 by 2 and log m
# by bit_length. No computation of the exponential-size integer C0.
for g in range(1,50):
    r=g+1
    R=monomials(g)
    assert R<=2**(5*g+2)
    if g in (2,8):
        assert R=={2:10,8:164560}[g]
    b=factorial(r)*r**r*(2*g)**g
    logC=(4*g)**r
    logC=logC.bit_length()+3*((4*b).bit_length()+12*R)
    l=4*(1+logC+(r**r).bit_length())
    assert 2*g*l>=R-1
    assert 4*(logC+(r**r).bit_length())<=l-3
    k=4*g*l
    M=100*k*k
    x=Q(1,64*g*M**3)
    for _ in range(3):
        assert g*k*k*x<Q(1,64)
        assert (k+2*k*g+96*k*k)<=M
        x*=M
    assert 2*x==Q(1,32*g)
print("shape constants with integral upper rounding",49)
