"""Exact controls for mixed spectators and localization to a phase."""
from fractions import Fraction as F
from itertools import product

def mul(a,b):
    return tuple(tuple(sum(u*v for u,v in zip(row,col)) for col in zip(*b)) for row in a)
def tr(a): return sum(a[i][i] for i in range(len(a)))
def star(a): return tuple(zip(*a))
def mm(*ops):
    op=ops[0]
    for b in ops[1:]:
        op=mul(op,b)
    return op
def ip(a,b): return tr(mul(star(a),b))
def heat(x,t): return ((F(1),F(0)),(F(0),x**t))
spec=wrong=0
for x,P,D,W,a,b in product((F(1,2),F(2,3),F(3,4)),(32,48,64),(2,3),(3,5),(1,2),(1,3)):
    E=lambda n: heat(x,n)
    X=((a,2),(-1,b))
    S=((F(1,4),F(a,8)),(F(-1,8),F(b,16)))
    side=P//2-D-W
    psi=E(P//2)
    ph=mm(E(D),star(S),E(side))
    assert ip(ph,mm(X,psi))==tr(mm(S,E(D),X,E(P-D-W)))
    assert ip(ph,mm(X,ph))==tr(mm(S,E(D),X,E(D),star(S),E(2*side)))
    wrong+=ip(ph,mm(X,ph))!=tr(mm(S,E(D),X,E(D),S,E(2*side)))
    spec+=1

# Fine field contains a binary global bit and arbitrary finite noise.
# Coarser observations flip the bit with Pr[flip]=1/4 independently.
# Approximate the true coarse tail by majority in two disjoint slabs.
from math import comb
prev=F(1)
for n in range(1,22,2):
    q=sum(F(comb(n,j)*3**(n-j),4**n) for j in range(n//2+1,n+1))
    assert 0<q<prev
    prev=q
    # Phase-dependent central moments +3 and -2, equiprobable phases.
    one=(3*(1-q)-2*q)/2
    two=(3*(1-q)**2-2*q*q)/2
    assert abs(one-F(3,2))<=3*q
    assert abs(two-F(3,2))<=4*q
    assert one!=two
    # Unrelated copies of the same bin would give wrong target.
    assert F(1,2)*F(3,2)!=F(3,2)
print(spec,wrong,11,prev)
