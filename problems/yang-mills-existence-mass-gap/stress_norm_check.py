#!/usr/bin/env python3
"""Exact finite algebra for the low-energy stress comparison manuscript.

Only Python standard-library integer and rational arithmetic is used. These
checks do not bound continuum Yang--Mills matrix elements.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from random import Random

rng=Random(586671)


def energy_paths():
    count=wrong=0
    for j in range(1,6):
        for idx in product(range(4),repeat=j+1):
            path=idx+(0,)
            for cut in range(j+1):
                jumps=[abs(path[k]-path[k+1]) for k in range(j+1) if k!=cut]
                assert path[0]+sum(jumps)>=max(path)
                product_weight=Q(7+path[0],7)
                for z in jumps:
                    product_weight*=Q(7+z,7)
                assert product_weight>=Q(7+max(path),7)
                if cut<j:
                    wrong+=path[0]+sum(jumps[1:])<max(path)
                count+=1
    assert wrong>0
    print(count,"deleted-edge paths;",wrong,"failures with an extra deletion")


def matrix_checks():
    d=5
    def mul(A,B):
        return [[sum(A[i][k]*B[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
    def add(A,B,c=1):
        return [[a+c*b for a,b in zip(r,s)] for r,s in zip(A,B)]
    for _ in range(12):
        A=[[rng.randrange(-4,5) for _ in range(d)] for _ in range(d)]
        B=[[rng.randrange(-5,6) for _ in range(d)] for _ in range(d)]
        X=add(B,list(zip(*B)))
        Qs=[[[int(i==j) for j in range(d)] for i in range(d)]]
        D=A
        for m in range(1,10):
            Qs.append(mul(Qs[-1],X))
            D=add(mul(X,D),mul(D,X),-1)
            C=[[0]*d for _ in range(d)]
            for k in range(m+1):
                C=add(C,mul(mul(Qs[k],A),Qs[m-k]),(-1)**(m-k)*comb(m,k))
            assert C==D
    print("108 noncommuting commutator expansions passed")


def cutoffs():
    n=0
    for j,theta,gamma,t in product(range(1,17), (Q(1,7),Q(2,3),Q(1)),(Q(1),Q(8,5),Q(2)),(23,91)):
        B=1+j*gamma*theta/2
        S=Q(t,B)
        R=1+j*theta/2
        assert S*(2+j*gamma*theta)==2*t
        assert R/B>=1/gamma
        assert R/B<=Q(2+theta,2+gamma*theta)
        assert 2*S+2*(theta*S/2)==t*2 if gamma==1 and j==1 else 2*S+2*(theta*S/2)<=2*t
        n+=1
    print(n,"energy cutoff identities and ratio checks passed")


def filter_cost():
    for t in range(2,150):
        J=t.bit_length()-1
        assert sum(2**k*Q(1,2**k) for k in range(J+1))==J+1
        assert sum(2**k*Q(1,2**k)**2 for k in range(J+1))<2
        for u in range(1,t+1):
            k=u.bit_length()-1
            assert Q(1)<=Q(u,2**k)<2 and k<=J
    print("148 filter support and variance controls passed")


def vacuum():
    # The first angular factor is the average of (1+cos angle)^2.
    angular=Q(4,3)
    # Integral over r+s<=1 of r^3 s^3 from two independent formulas.
    radial=sum(Q((-1)**k*comb(4,k),4*(4+k)) for k in range(5))
    assert radial==Q(factorial(3)**2,factorial(8))
    # Remaining coefficient after multiplying by pi^4.
    assert angular*16*radial/(8*2**6)==Q(1,26880)
    for j in range(1,51):
        assert factorial(5+j)>=factorial(j)*factorial(5)
    for delta in (Q(1,10),Q(1),Q(3),Q(12)):
        p=delta/(3+delta)
        assert p/(1-p)==delta/3
    print("scalar shell coefficient, 50 moment and four rate checks passed")


if __name__=="__main__":
    energy_paths()
    matrix_checks()
    cutoffs()
    filter_cost()
    vacuum()
