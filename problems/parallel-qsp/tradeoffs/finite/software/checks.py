"""Exact finite checks. Run with python3 -BSO software/checks.py."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

checks = Counter()


def verify(ok, label):
    if not ok:
        raise ArithmeticError((label, checks[label]))
    checks[label] += 1


# Scores below are twice k times a coordinate of a count vector.
for k in range(2, 15):
    score = [[2 * (c - k * (x < c)) for x in range(k)] for c in range(k)]
    h = 2 * (k * k // 4)
    for c in range(k):
        for d in range(k):
            val = sum(map(max, score[c], score[d]))
            verify(val == 2 * abs(c - d) * (k - abs(c - d)) <= h,
                   "two signed profiles")
    best = [0] * k
    for mask in range(1 << (k - 1)):
        S = [0] + [j for j in range(1, k) if mask & (1 << (j - 1))]
        m = len(S) - 1
        b = [max(score[j][x] for j in S) // 2 for x in range(k)]
        verify(b == [max(j for j in S if j <= x) for x in range(k)],
               "staircase")
        for j in S:
            val = sum(map(max, b, score[j]))
            bound = 2 * k * k * m if m else 0
            verify(val * (3 * m + 1) <= bound, "every one-end bound")
            best[m] = max(best[m], val)
    verify(best[1] == h, "three-site coefficient")
    if k <= 9:
        print("k", k, "coefficients r=2,...,k+1",
              *[str(Q(max(x, h), 2 * k * k)) for x in best])
for m in range(1, 35):
    k = 3 * m + 1
    S = tuple(range(0, 2 * m + 1, 2))
    top = max(sum(max(max(d for d in S if d <= x), 2 * c * (c <= x))
                  for x in range(k)) for c in S)
    verify(top == 2 * k * m, "limiting geometric bound attained on a grid")

rng = Random(23012601)
for k in range(2, 144):
    h = Q(k * k // 4, k)
    a = k // 2
    for rem in range(k):
        for q in (1, 4, 687, 10**50):
            n = k * q + rem
            N = Q(n - a, a)
            min_ordinary = (k - a) * q + max(0, rem - a)
            verify(min_ordinary >= N * h and N >= Q(n, k),
                   "lower counts all degree residues")

for k in range(2, 42):
    for _ in range(24):
        h = Q(k * k // 4, k)
        u = [Q(rng.randint(-1000, 1000), 79) for j in range(k)]
        v = [Q(rng.randint(-1000, 1000), 37) for j in range(k)]
        m = (sum(u)-sum(v)) / k
        t = [a-b-m for a, b in zip(u, v)]
        l = Q(rng.randrange(18), 17)
        a = [x-(1-l)*z for x, z in zip(u, t)]
        b = [y+l*z for y, z in zip(v, t)]
        verify(sum(map(max, a, b)) == max(sum(u), sum(v)),
               "continuous matching")
        step = Q(rng.randrange(1, 103), 102)
        y = [z / step for z in t]
        c = [z // 1 for z in y]
        order = sorted(range(k), key=lambda j: c[j]-y[j])
        for j in order[:-sum(c)]:
            c[j] += 1
        verify(sum(c) == 0 and sum(max(0, z-r) for z, r in zip(y,c)) <= h,
               "integral rounding")
        moved = [x-step*z for x, z in zip(u,c)]
        verify(sum(map(max, moved, v)) <= max(sum(u),sum(v)) + h*step,
               "rounded matching on signed ceilings")


# Three distinct sites 0,1,2i. Compute enclosures of squared norms, with
# exact bisection on an interior stationary point when one exists.
@lru_cache(None)
def norm2(a, b, c):
    def interval(l, h):
        bottom = l**(2*a) * (1-h)**(2*b) * (4+l*l)**c
        top = h**(2*a) * (1-l)**(2*b) * (4+h*h)**c
        return bottom, top

    if not b:
        return interval(Q(1), Q(1))
    if not a:
        return interval(Q(0), Q(0))
    # The derivative of the logarithmic derivative is strictly negative
    # on the open real interval for c<=3 and a+b>=1.
    if c > 3:
        raise ValueError(c)
    l, h = Q(0), Q(1)
    for _ in range(100):
        x = (l+h)/2
        if a/x - b/(1-x) + c*x/(4+x*x) >= 0:
            l = x
        else:
            h = x
    return interval(l,h)


def allocations(m, sizes, pre=()):
    if len(sizes) == 1:
        yield pre+(m,)
        return
    for head in product(*(range(t+1) for t in m)):
        if sum(head) != sizes[0]:
            continue
        rest = tuple(x-y for x,y in zip(m,head))
        yield from allocations(rest, sizes[1:], pre+(head,))


# Count multiplicity matrices for a single prescribed sequence of loads.
for m,k,expected in [((5,4,3),4,364), ((8,5,2),5,1165),
                     ((4,7,3),3,125), ((1,8,1),5,25)]:
    q, rem = divmod(sum(m),k)
    sizes = (q+1,)*rem + (q,)*(k-rem)
    best_lo, best_hi = None,None
    full_lo, full_hi = norm2(*m)
    matrices = 0
    for cols in allocations(m,sizes):
        matrices += 1
        lo = prod(norm2(*c)[0] for c in cols) / full_hi
        hi = prod(norm2(*c)[1] for c in cols) / full_lo
        verify(hi >= 1 and lo <= hi, "actual three-site products")
        best_lo = lo if best_lo is None else min(best_lo,lo)
        best_hi = hi if best_hi is None else min(best_hi,hi)
    verify(matrices == expected, "matrix counts for ordered loads")
    verify(best_hi-best_lo < Q(1,10**20), "minimum interval width")
    print("ordered loads", sizes, "count matrices", matrices)
    print("support 0,1,2i multiplicities",m,"k",k,"K^2 enclosed by",
          (best_lo * 10**12 // 1, 1 + best_hi * 10**12 // 1), "x 10^-12")
for key in sorted(checks):
    print(key,checks[key])
