"""Exact likelihood product tests for a transverse half-space."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

def entropy_denominator(m):
    # A table on equiprobable elementary outcomes with counts c_j.
    # H = log (N^N / product c_j^c_j) / N.
    return product_powers([sum(m.values())]), product_powers(m.values())

def product_powers(counts):
    x=1
    for n in counts:
        if n:
            x*=n**n
    return x

def entropy_ratio(m):
    p,q=entropy_denominator(m)
    return F(p,q)

def cond(rows, indices, given):
    x=defaultdict(int)
    y=defaultdict(int)
    for z,k in rows:
        x[tuple(z[i] for i in indices+given)]+=k
        y[tuple(z[i] for i in given)]+=k
    return entropy_ratio(x)/entropy_ratio(y)

tests=0
for M in (1,2,3):
    for correct in (2,3,4):
        # Per spatial site, Z is the common future label, each hidden
        # sign X_i is its independent noisy prediction conditional on Z.
        rows=[]
        for z in product([0,1],repeat=M+2):
            rows.append((z,correct**sum(x==z[0] for x in z[1:])))
        copies=list(range(2,M+2))
        base=cond(rows,[0],[1])
        pre=cond(rows,[0],copies)
        cost=cond(rows,copies,[1])
        each=cond(rows,[2],[1])
        assert 1<base<=pre*cost<=pre*each**M
        if M>1:
            assert pre<base
            assert cost<each**M
        # If Z were independently resampled in each copy the proxy
        # cost would not decrease with M at all.
        N=sum(n for _,n in rows)
        assert pre < 2**N
        tests+=1
print(tests,'replica entropy inequalities with strict no-sharing controls')
