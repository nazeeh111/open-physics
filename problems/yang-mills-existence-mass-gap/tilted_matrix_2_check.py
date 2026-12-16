"""Galerkin recurrence with a noncommuting spectral compression."""
from fractions import Fraction as F
from random import Random

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mv(A,x): return [dot(row,x) for row in A]
def diag(f,x): return [a*b for a,b in zip(f,x)]
def add(a,b): return [x+y for x,y in zip(a,b)]
def sub(a,b): return [x-y for x,y in zip(a,b)]
rng=Random(1008)
good=wrong=0
for n in range(2,9):
    for j in range(30):
        A=[[F(rng.randint(-6,6),5) for _ in range(n)] for _ in range(n)]
        T=[[int(a==b)+dot(a,b) for b in A] for a in A]
        chi=[[F(rng.randint(0,6),6) for _ in range(n)]]
        chi.append([1-c for c in chi[0]])
        # Equation on the first n-1 coordinates only.
        u=[rng.randint(-9,9) for _ in range(n-1)]+[0]
        v=mv(T,u)
        v[-1]+=10
        for f in chi:
            z=diag(f,u)
            lhs=dot(z,mv(T,z))
            term=dot(z,diag(f,v))
            remainder=0
            for g in chi:
                x=diag(g,u)
                remainder+=dot(z,sub(mv(T,diag(f,x)),diag(f,mv(T,x))))
            assert lhs==term+remainder
            if lhs!=term-remainder: wrong+=1
            good+=1
for q in [F(1001,1000),F(9,8),F(5,4),F(2),F(10)]:
    p=(1+q)/2
    assert 1<p<q
    assert 2*p-2*q<0 and 2*q-p>0
    # At the boundary p=q, the near-band absorption argument
    # has no vanishing logarithmic coefficient to dominate constants.
    assert 2*q-2*q==0
print(good,'Galerkin identities,',wrong,'wrong-sign failures, 5 endpoint tests')
