"""Exact separation over every packable product of squared Chebyshev polynomials.

Applying a letter averages three shifts of an even dual vector. An infinity
bound on the remaining shifts cuts entire subtrees of integer partitions.
"""
from math import isqrt, lcm


def separate(y, k, limit, scale, packing, retain=64):
    """Find violated column constraints, retaining the strongest per total.

    y is rational in the nonnegative Laurent coordinates and already scaled
    to the desired integer prices. A packing oracle is only needed when a
    cheap lower bound on a word's price cannot exclude a violation.
    """
    n = k*limit
    if len(y) != n+1:
        raise ValueError("dual dimension")
    den = lcm(*(c.denominator for c in y))
    initial = [int(den*c) for c in y]
    initial[0] *= 2
    prices = [isqrt((1+d)*scale**2) if scale > 1 else 1 for d in range(limit+1)]
    bad = {}
    visited = 0

    def visit(v, divisor, word, high, room):
        nonlocal visited
        visited += 1
        low = max(word[-1] if word else 0, limit-room//k)
        test = prices[low]*divisor
        d = None
        if abs(v[0]) > test:
            d = packing(word, k)
            if d > limit:
                return
            if abs(v[0]) > prices[d]*divisor:
                old = bad.get(room)
                b = prices[d]*divisor
                if old is None or old[0]*b < old[1]*abs(v[0]):
                    bad[room] = abs(v[0]), b, word
        if not room:
            return
        test = prices[max(low if d is None else d, limit-(room-1)//k)]*divisor
        if max(v) <= test and min(v) >= -test:
            return
        for a in range(min(room, high), 0, -1):
            u = [v[abs(i-a)]+2*v[i]+v[i+a] for i in range(room-a+1)]
            visit(u, 4*divisor, (a,)+word, a, room-a)

    visit(initial, 2*den, (), limit, n)
    return [bad[t][2] for t in sorted(bad)[:retain]], visited
