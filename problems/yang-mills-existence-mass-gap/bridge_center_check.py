"""Finite checks of dual routing and the variable-time interpolation estimate."""
from itertools import product
from collections import Counter
from random import Random
from fractions import Fraction as Q


def dual(h, m, seed):
    rng = Random(seed)
    zero = (0,0,0)
    vertices = list(product(range(h),repeat=3))
    edges = [(x,i) for x in vertices for i in range(3)]

    def inc(x,d,b):
        v = list(x)
        v[d] = (v[d]+b)%h
        return tuple(v)

    def invariants(flow):
        bd = Counter()
        wrap = [0,0,0]
        for (x,i),c in flow.items():
            bd[inc(x,i,1)] += c
            bd[x] -= c
            if x[i] == h-1:
                wrap[i] += c
        return ({x:a%m for x,a in bd.items() if a%m}, [x%m for x in wrap])

    original = Counter({e:rng.randrange(m) for e in edges})
    bd, wrap = invariants(original)
    assert sum(bd.values())%m == 0
    routed = Counter()
    for x, q in bd.items():
        pos = zero
        for i in range(3):
            for _ in range(x[i]):
                routed[pos,i] += q
                pos = inc(pos,i,1)
    assert invariants(routed)[0] == bd
    assert not any(invariants(routed)[1])
    for i in range(3):
        pos = zero
        for _ in range(h):
            routed[pos,i] += wrap[i]
            pos = inc(pos,i,1)
    assert invariants(routed) == (bd,wrap)
    return int(any(wrap))


checks = 0
for r in range(1,101):
    for other in range(max(1,r-2),r+1):
        for t in {0, other, r, r+1, other-1, r//2}:
            err = abs(max(0,1-Q(t,r))-max(0,1-Q(t,other)))
            assert err <= Q(2,r)
            checks += 1
        assert r <= 3*other
cases = list(product((3,4,5), (2,3,4,5), range(6)))
wrong = sum(dual(*c) for c in cases)
print(checks, "coefficient comparisons,",len(cases),"routings,",wrong,
      "missed periods without the homology correction.")
