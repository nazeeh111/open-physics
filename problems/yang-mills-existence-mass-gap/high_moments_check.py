"""Finite controls for High moments of separated Wilson insertions.

Uses only Python's standard library. No sampling or continuum inference.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import log, sqrt, exp, prod


def subsets(s):
    t = s
    while True:
        yield t
        if t == 0:
            break
        t = (t - 1) & s


def joined_gas(n):
    # Alternating, nonmultiplicative small weights. Singleton baselines are not 1.
    end = (1 << n) - 1
    all_j = range(end + 1)
    terms = [Q((-1)**(i.bit_count()+1), 31 + i) + (1 if i.bit_count() == 1 else 0)
             for i in all_j]

    @cache
    def partitions(s):
        if s == 0:
            return ((),)
        a = s & -s
        return tuple((a | u,) + rest for u in subsets(s ^ a)
                     for rest in partitions(s ^ a ^ u))

    def value(pi, mask=0):
        return prod(terms[u] if not (u & mask)
                    else Q(int(u.bit_count() == 1)) for u in pi)

    def joined(pi, psi, target):
        z = target & -target
        for _ in range(n):
            for u in pi + psi:
                if z & u:
                    z |= u
        return z == target

    g = [sum(value(pi) for pi in partitions(s)) for s in all_j]
    assert min(g) > 0
    for s in all_j:
        for mask in subsets(s):
            assert sum(value(pi, mask) for pi in partitions(s)) == g[s ^ mask]
    trials = 0
    for ma, mb in ((1, 2), (5, 2), (7, 8), (6, 9)):
        both = ma | mb
        p = [g[s] * g[s & ~both] for s in all_j]
        q = [g[s & ~ma] * g[s & ~mb] for s in all_j]
        delta = [Q()] * (end + 1)
        for s in range(1, end + 1):
            delta[s] = sum(value(pi) * value(psi, both)
                           - value(pi, ma) * value(psi, mb)
                           for pi, psi in product(partitions(s), repeat=2)
                           if joined(pi, psi, s))
            if not (s & ma and s & mb):
                assert delta[s] == 0
        assert any(t < 0 for t in delta)
        for s in all_j:
            for sign, x, y in ((+1, p, q), (-1, q, p)):
                conv = sum(y[s ^ t] * sum(prod(sign * delta[u] for u in pi)
                           for pi in partitions(t)) for t in subsets(s))
                assert x[s] == conv
                trials += 1
    return trials


def two_telescopes(k, coupled):
    # Reveal one common sign initially. At each step, all signs in a row are
    # independent unless coupled=True. Each active set may see the whole past.
    expected = [Q()] * 4
    slots = k if not coupled else 1
    for z in product((-1, 1), repeat=1 + 2*slots):
        x = [z[1+i % slots] for i in range(k)]
        y = [z[1+slots+i % slots] for i in range(k)]
        t = [0 if i == 0 and z[0] > 0 else
             1 if x[(i+1) % k] < 0 else 2 for i in range(k)]
        def factor(i, j):
            return z[0] + x[i] * (j >= 1) + x[i] * y[i] * (j == 2)
        weight = Q(2 + z[0], 3 * (2 ** len(z)))
        for j in range(3):
            expected[j] += weight * prod(factor(i, j) for i in range(k))
        expected[3] += weight * prod(factor(i, t[i]) for i in range(k))
    if coupled:
        assert expected[0] != expected[2] and expected[2] != expected[3]
    else:
        assert len(set(expected)) == 1
    return 1


def scales():
    count = 0
    for k in (*range(1, 50), *(10**j for j in range(2, 101))):
        u = sqrt(log(k+2))
        for logb in (10*u, 6*exp(5*u), 1e5 + 5*exp(5*u)):
            low = 100 * max(logb, exp(5*u))
            high = low + 100*log(2)
            assert low > 30*(logb + log(k))
            assert log(high) <= log(150) + 0.5 * logb
            assert low/10 > 2*max(logb, exp(5*u)) + log(k)
            count += 1
    # Precise lattice centering for the transfer estimate
    for p, q, layers in product(range(4, 48, 4), (1, 3, 7, 105), (1, 5, 21)):
        l = p*q*layers
        w = p * layers // 2
        centers = {k*w+w//2 for k in range(2*q)}
        assert len(centers) == 2*q
        assert all(c % layers == 0 and 0 <= c < l for c in centers)
        count += 1
    return count

if __name__ == "__main__":
    print("Signed convolution identities", joined_gas(5))
    print("Stopped martingale controls",
          sum(two_telescopes(k, coupled)
              for k, coupled in product(range(2, 7), (True, False))))
    print("Scale and centering checks", scales())
