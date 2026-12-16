"""Finite exact-weight controls of the two-list entropy chain."""
from collections import defaultdict
from functools import lru_cache
from itertools import product, permutations
from math import log
from fractions import Fraction as Q
from random import Random

rng=Random(617983)
states=list(product(range(2),repeat=8))
A=(0,1,2)
B=(3,4,5)
T=(6,)
R=(6,7)
checks=failures=0
for trial in range(8):
    weights=[rng.randrange(1,40) for x in states]
    total=sum(weights)
    @lru_cache(None)
    def h0(arr):
        d=defaultdict(int)
        for x,v in zip(states,weights):
            d[tuple(x[u] for u in arr)]+=v
        assert sum(d.values())==total
        return -sum(v*log(v/total)/total for v in d.values())
    def h(arr):
        return h0(tuple(sorted(set(arr))))
    def hc(a,c):
        return h(a+c)-h(c)
    def mi(a,b,c=()):
        return hc(a,c)-hc(a,c+b)
    for order in permutations(range(3)):
        xa=xb=()
        pred=pair=broken=0
        for i in order:
            ai=(A[i],)
            bi=(B[i],)
            C=R+xa+xb
            pred+=mi(ai,C,T)+mi(bi,C,T)
            pair+=mi(ai,bi,C)
            broken+=mi(ai,R+xa,T)+mi(bi,R+xb,T)
            xa+=ai
            xb+=bi
        target=sum(hc((i,),T) for i in A+B)-hc(A+B,R)
        assert pair<=mi(A,B,R)+1e-11
        assert abs(pred+pair-target)<1e-11
        assert abs(target-(sum(hc((i,),T) for i in A+B)-h(A)-h(B)
                           +mi(A,R)+mi(B,R)+mi(A,B,R)))<1e-11
        failures+=abs(broken+pair-target)>1e-6
        checks+=1
assert failures>0
for p in range(4,66,2):
    theta=Q(1,2)-Q(1,p)
    power=4/(2*theta)
    assert power*(1-Q(2,p))==4
    assert power>4
# Normalization factor: m layers at spacing s' in a large cube.
for s in (32,64,192):
    for n in range(2,28,2):
        L=n*s
        for done in range(4):
            markers=n**4//(2**done)
            assert Q(n*L**3,markers)==2**done*s**3
print("exact-weight entropy chains",checks,"wrong-history controls",failures)
print("moment exponents",31,"layer normalizations",156)
