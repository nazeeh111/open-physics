#!/usr/bin/env python3
"""Exact analytic and finite diagnostics for §9 and the binary split interface.

This checks bookkeeping and scale comparisons only. It does not implement
the continuous optimization, or estimate the asymptotic power saving.
"""
from fractions import Fraction as F
from math import ceil, floor
from functools import lru_cache
from itertools import product

def check(ok, *context):
    if not ok:
        raise ValueError(context)

def target(L):
    mu=min(L,1-L)
    M=max(3, ceil(1/mu))
    a,b,c,d=F(1),F(0),M*mu-1,F(0)
    if L>F(1,2):
        a,b,c,d=1-a,1-b,1-c,1-d
    return M,a,b,c,d

def trial(n,h):
    L=F(h,n)
    mu=min(L,1-L)
    M,a,b,c,d=target(L)
    # d abbreviates the repeated fourth and subsequent target.
    check(1<=M*mu<=F(3,2))
    check(a+b==1 and a+b+c+(M-3)*d==M*L and 0<=c<=1)
    check(abs(a-L)+abs(b-L)+abs(c-L)+(M-3)*abs(d-L)<=3)
    # A continuum check for arbitrary displacements f_i-f_1 in [-1,1].
    # The label of the third copy is left to the ordinary procedure.
    for t1,t2 in product((0,1),repeat=2):
        charge=t1+t2-1
        check(charge==-1 or charge==0 or charge==1)
        coeff=(t1-L,t2-L,c-L,d-L)
        check(sum(coeff[:3])+(M-3)*coeff[-1]==charge)
        norm=2*(abs(coeff[1])+abs(coeff[2])+(M-3)*abs(coeff[3]))
        check(norm<=8)
        # Residue after attaching the third copy or leaving it as a base.
        for t3 in (0,1):
            check((2*(charge+t3-c)+2*M*L)%2==0)
    # Use the proposed ceil in Z. Larger values than 1/mu also tested.
    Z=max(n.bit_length()+4,ceil(1/mu))
    for e in (3,5):
        A=2*Z**e
        m=floor(A*L)
        check(min(m,A-1-m)>Z**(e-1))
        tail=A*L-m
        for u in (0,1):
            for w in (-Z**(e-1),0,Z**(e-1)):
                check(0<=m+w<=A-1)
                check(2*(m+w+u-A*L)==2*w+2*(u-tail))

def label_trials():
    simple=0
    for n in range(2,100):
        for h in range(1,n):
            trial(n,h)
            simple+=1
    growth=0
    largest_size=0
    for j in (4,8,16,32,64,128,256,512,1024):
        # Exact counterexample to raw M<=Z, with log(10n)<6j+1.
        h=2**j
        n=(6*j+1)*h+1
        Z=F(n,h)
        check((10*n).bit_length()<=6*j+1)
        check(target(F(h,n))[0]==6*j+2>Z)
        for k in (h,n-h):
            trial(n,k)
            growth+=1
        # Subpower family with log Z / log n asymptotic to 1/j.
        if j<=128:
            h=2**(j**2-j)
            n=(2**j+1)*h+1
            for k in (h,n-h):
                trial(n,k)
                largest_size=max(largest_size,target(F(k,n))[0])
                growth+=1
    print("Split fractions",simple,"large fractions",growth,"largest M",largest_size)
    print("M > Z before ceiling for 9 denominator choices and their complements")

def asymptotic_terms():
    # Integer log2 proxy, T'=j^4, S'=log2 Z=j^3, hence Z=2^(j^3).
    # Known log(2) factors make no difference to these ratios.
    # The reference penalty divided by log n has square S'/T'.
    # The uncorrected reference loss / T' had square S'^2/T'.
    for j in (10,100,1000,10000,10**8,10**32):
        T=j**4
        S=j**3
        check(F(S,T)==F(1,j) and F(S**2,T)==j**2)
        for P in (1,129,10**12):
            # Count disjoint successive log intervals in length T.
            # Each consumes P*S except for an enlargement margin <=S/2.
            count=1+T//(P*S-S//2)
            check(count*S<=S+2*F(T,P))
            # Omitted dyadic levels in the last descent, before fixing B.
            check(4*S.bit_length()+20<P*S)
    print("Subpower stress exponents",6,"cutoff choices",3)

@lru_cache(None)
def tree(k):
    if k==1:
        return (1,0,1)
    l,r=k//2,(k+1)//2
    check(3*l>=k and 3*r<=2*k)
    la,lb,lc=tree(l)
    ra,rb,rc=tree(r)
    return la+ra,lb+rb+1,k*lc*rc

def allwidth():
    for k in range(2,4097):
        leaves,nodes,P=tree(k)
        check(leaves==k and nodes==k-1 and P<=2**(4*k),k)
        for D in (1,k-1,k+1,3*k-2,37*k+1):
            q=(D+k-1)//k
            r=k*q-D
            check(0<=r<k and 4**r<=2**r*2**(k-1))
    print("Binary widths",4095,"padding cases",4095*5)

if __name__=="__main__":
    label_trials()
    asymptotic_terms()
    allwidth()
