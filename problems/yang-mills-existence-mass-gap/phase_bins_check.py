"""Spectral alias and graph-norm tests for mixed phase words."""
from fractions import Fraction as Q
from itertools import product
from random import Random

boosts=0
for e in range(1,10):
    for p in range(-e,e+1):
        orbit=[]
        for j in range(1,13):
            q=Q(j,4)
            orbit.append(((e+p)*q-(e-p)/q)/2)
        assert all(a<b for a,b in zip(orbit,orbit[1:]))
        boosts+=1
assert len({Q() for _ in range(12)})==1 # the zero four-vector

# Local commuting operators D on the left and W on the right of
# a tensor product. The vacuum may be entangled.
def vec(mat,x):
    return [sum(a*b for a,b in zip(row,x)) for row in mat]
def sq(x): return sum(a*a for a in x)
def inner(x,y): return sum(a*b for a,b in zip(x,y))
def adj(a): return list(zip(*a))
def squared(D,x): return vec(adj(D),vec(D,x))
rng=Random(1283)
tested=bad=0
for _ in range(200):
    mat=lambda n:[[rng.randint(-3,3) for _ in range(n)] for _ in range(n)]
    idx=list(product(range(2),repeat=2))
    d,w=mat(2),mat(2)
    D=[[d[i][k]*(j==l) for k,l in idx] for i,j in idx]
    W=[[w[j][l]*(i==k) for k,l in idx] for i,j in idx]
    x=[rng.randint(-3,3) for _ in range(4)]
    y=squared(D,squared(D,x))
    v=squared(W,x)
    lhs=sq(squared(D,vec(W,x)))
    assert lhs==inner(y,v)
    assert lhs**2<=sq(y)*sq(v)
    wrong=mat(4)
    bad+=sq(squared(D,vec(wrong,x)))!=inner(y,squared(wrong,x))
    tested+=1
assert bad>100
# Graph convergence does not follow from Hilbert norm convergence.
# pi_n=2^-n, D_n=n, v_m(2m)=2^m/(2m).
for m in range(1,35):
    n=2*m
    norm2=Q(1,2**n)*Q(2**m,n)**2
    assert norm2==Q(1,n*n) and norm2*n*n==1
print("strict boost orbits",boosts)
print("commuting graph checks, noncommuting failures",tested,bad)
print("unbounded graph countercontrols",34)
