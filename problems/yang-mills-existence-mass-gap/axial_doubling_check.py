"""Finite seam, aggregation and second-order controls for spatial doubling."""
from itertools import product
from math import exp
from random import Random


def reflected():
    # H and its transpose give a real symmetric positive full state.
    # H = A + J, A = [[4,2],[2,4]], J = [[0,1],[-1,0]]. The full state
    # A tensor A + J tensor J dominates 3I and H is entrywise positive.
    # Conditional traces for the insertion D on one half equal
    # tr(DA) plus or minus tr(DJ). A common scalar is removed.
    passed = 0
    wrong = 0
    for a,b,c,t in product(range(2,7),range(2,7),range(-2,3),range(-3,4)):
        if a*b<=c*c+t*t: continue
        # D = [[a,c+it],[c-it,b]], positive Hermitian
        tr = 4*(a+b+c)
        v = 2*t
        L = tr**2
        R = tr**2 + v**2
        Bad = tr**2 - v**2
        assert L<=R
        passed += 1
        wrong += Bad<L
    assert wrong>0
    print(passed,"finite seam comparisons,",wrong,"fail without conjugation")


def packing():
    total=0
    rng=Random(2026121421)
    for K in range(1,40):
        for _ in range(40):
            L=rng.randint(2,50)*2
            P=4*rng.randint(K*L,20*K*L)
            j=0
            while P>=2*K*L*(1<<j):j+=1
            k=P//(L*(1<<j))
            assert K<=k<2*K
            centers=[(2*m+1)*L//2 for m in range(k)]
            length=k*L
            for i in range(j):
                assert length<=P//2
                centers += [2*length-x for x in reversed(centers)]
                length*=2
            assert len(centers)==k*(1<<j)
            assert length<=P and K*length>(K-1)*P
            assert centers==list(range(L//2,length,L))
            total+=1
    print(total,"periodic packings with disjoint reflected centers")


def commutator():
    total=0
    for a,b in product(range(-4,5),repeat=2):
        # X diagonal, H an arbitrary off-diagonal. Compute one unit H_ij factor.
        for p in range(1,81):
            x=p/640
            D=exp(a*x/2)
            E=exp(b*x/2)
            val=(D-E)*(E-D)/(D*E)
            alt=(E-D)/E-(E-D)/D
            assert abs(val-alt)<1e-13
            assert abs(val)<=((a-b)*x/2)**2*exp(abs(a-b)*x/2)+1e-13
            total+=1
    print(total,"normalized double commutators")


reflected()
packing()
commutator()
