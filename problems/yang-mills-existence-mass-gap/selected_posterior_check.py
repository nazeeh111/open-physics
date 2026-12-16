"""Independent controls for selected two-level posterior estimates."""
from itertools import product
from math import log, fsum
from random import Random
from fractions import Fraction as Q

def marginal(law, coordinates):
    sums = {}
    for x, p in law.items():
        k = tuple(x[i] for i in coordinates)
        sums[k] = sums.get(k, Q()) + p
    return sums

def h(law, ids):
    return -fsum(p * log(p) for p in marginal(law, ids).values() if p)

def info(law, a, b, m):
    return h(law, a+m) + h(law, b+m) - h(law, m) - h(law, a+b+m)

def control(law):
    full = info(law, [0], [1,3], [2])
    mixed = info(law, [0], [3], [2])
    post = info(law, [0], [1], [2,3])
    assert abs(full - mixed - post) < 1e-13
    assert info(law, [0], [1], [2]) <= full + 1e-13
    def expectation(x, ids):
        p = marginal(law, ids)
        m = marginal(law, ids+[0])
        t = tuple(x[i] for i in ids)
        return m.get(t+(1,), 0) / p[t]
    for small, cost in [([2], full), ([2,3], post)]:
        resid2 = sum(p*(expectation(x,[1,2,3])-expectation(x,small))**2 for x,p in law.items() if p)
        assert float(resid2)**2 <= 4 * max(0, cost) + 1e-13

rng = Random(12014)
for _ in range(75):
    samples = {x: rng.randrange(1,21) * (rng.randrange(3) if x[1] else 1)
               for x in product(range(2), repeat=4)}
    total = sum(samples.values())
    control({x: Q(p, total) for x,p in samples.items()})
for n in range(1,15):
    law = {(q % 2, q % 2, q): Q(1, 2*n) for q in range(2*n)}
    assert abs(info(law,[0],[1],[2])) < 1e-13
    law = {(x,x,t): Q(1,2*n) for x in range(2) for t in range(n)}
    assert abs(info(law,[0],[1],[2])-log(2)) < 1e-13
print("75 binary laws, 150 conditional predictor bounds, 14 oscillating-conditioning controls")
