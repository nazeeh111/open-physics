"""Finite conditional-information and shell-distance controls."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

# Factor whose log, divided by total counts, is conditional information.
def factor(rows,X,Y,Z=()):
    def p(I):
        tab=Counter()
        for x,w in rows:
            if w:
                tab[tuple(x[i] for i in I)]+=w
        z=1
        for w in tab.values():
            z*=w**w
        return z
    return Q(p(X+Y+Z)*p(Z),p(X+Z)*p(Y+Z))

# Hidden constant, observed on all links or on one exceptional link.
narrow=0
for m in range(1,19):
    X=tuple(range(m))
    V=(m,)
    Y0=(m+1,)
    Yfar=tuple(range(m+2,2*m+2))
    for mode in (0,1):
        rows=[((z,)*(m+2)+(mode*z,)*m,1) for z in (0,1)]
        assert factor(rows,X,V,Y0+Yfar)==1
        assert factor(rows,X,Y0,Yfar)==(4 if mode==0 else 1)
        narrow+=1


# Move older conditioning to the first argument. Deletion alone fails.
rng=Random(883)
tested=wrong=0
for _ in range(300):
    rows=[(z,rng.randrange(5)) for z in product((0,1),repeat=4)]
    lhs=factor(rows,(0,),(3,),(1,2))
    rhs=factor(rows,(0,1),(3,),(2,))
    assert lhs<=rhs
    assert rhs==lhs*factor(rows,(1,),(3,),(2,))
    wrong+=int(lhs>factor(rows,(0,),(3,),(2,)))
    tested+=1
assert wrong
# Minimal exterior cost geometry with a ratio of three or more.
gaps=0
for ratio in (3,5,7,11):
    for k in range(32):
        u=Q(ratio**(k+1),2**k)
        assert u>=3*Q(3,2)**k
        assert ratio**(k+1)<=u**3
        assert u/4>=Q(3,4)*Q(3,2)**k
        gaps+=1
print("deterministic tails, chain tests, deletion failures, mesh gaps",
      narrow,tested,wrong,gaps)
