"""Exact transfer identities and stability tests for the rank bootstrap."""
from fractions import Fraction as Q
from math import comb, prod
from itertools import product


def brackets(lengths,x):
    return [tuple((1+sgn*x**n)**(prod(lengths)//n) for sgn in (1,-1))
            for n in lengths]


def spectrum(lengths,j,x):
    V=prod(lengths)//lengths[j]
    own=[(2*comb(V,k),x**k) for k in range(2,V+1,2)]
    foreign=[]
    for i,n in enumerate(lengths):
        if i!=j:
            deg=V//n
            foreign.extend([(1,(1+s*x**n)**deg) for s in (1,-1)])
    return own+foreign, foreign


def traces():
    n=0
    for D in (2,3,4):
        for lengths in product((2,3,4),repeat=D):
            x=Q(1,3)
            b=brackets(lengths,x)
            additive=sum(u+v for u,v in b)-2
            multiplicative=prod(u+v for u,v in b)/2
            for j,k in enumerate(lengths):
                factors,other=spectrum(lengths,j,x)
                assert sum(a*t**k for a,t in factors)==additive
                assert len(other)==2*(D-1)
                assert max(t for a,t in other)>1
                assert sum(a for a,t in factors if t>x*x)<=2*(D-1)
                V=prod(lengths)//k
                foreign=[1]
                for l in range(0,len(other),2):
                    foreign=[a*t for a in foreign for _,t in other[l:l+2]]
                assert len(foreign)==2**(D-1)
                own=sum(comb(V,l)*x**(l*k) for l in range(0,V+1,2))
                assert sum(t**k for t in foreign)*own==multiplicative
                n+=1
    return n

def power_sums():
    n=bad=0
    for k,m in product(range(1,41),range(1,18)):
        # Splitting a double top eigenvalue at u. Power sums change
        # quadratically while the largest root moves by u.
        u=Q(1,2**k)
        pair=[1+u,1-u]
        b=(Q(1),Q(2,3),Q(0))
        P=lambda x:x*prod((x-t)**2 for t in b)
        assert P(pair[0])>=u*u/9
        defect=sum(v**m for v in pair)-2
        assert 0<=defect<=2**m*u*u
        if u>defect*1000 and m>1:
            bad+=1
        n+=1
    return n,bad


def bands():
    n=0
    for d in range(1,5):
        for h in range(2,16):
            for A in range(1,9):
                # dyadic telescoping increments, with and without a
                # time side held fixed, use the exact volume ratio.
                u=Q(1,2**d)
                a=Q(A,h**d)
                assert sum(a*u**j for j in range(15))<=a/(1-u)
                n+=1
    return n


if __name__=="__main__":
    print('Permutation-symmetric transfer identities',traces())
    print('Power-sum controls and failed linear stability',power_sums())
    print('Dyadic volume controls',bands())
