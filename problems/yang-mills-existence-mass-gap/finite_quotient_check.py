#!/usr/bin/env python3
"""Exact controls for Wilson pressure after observing links modulo a finite subgroup.

These test finite algebra and a positive marked expansion with nonconstant
single-edge probabilities.  They are not simulations or tests of continuum
extrapolation.  The finite group in the word check is only an algebraic
model, not a substitute for connectedness in the orbit bound.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import prod
from random import Random

PERMS = tuple(permutations(range(3)))
ONE = (PERMS[0], 0)
SWAP = ((1, 0, 2), 0)
GROUP = tuple(product(PERMS, (0, 1)))
CENTER = (ONE, (PERMS[0], 1))
REPS = (ONE, SWAP)
H = tuple(product((PERMS[0], SWAP[0]), (0, 1)))


def times(a, b):
    return (tuple(a[0][i] for i in b[0]), a[1] ^ b[1])


def inv(a):
    return (tuple(a[0].index(i) for i in range(3)), a[1])


def word(a, b, c, d):
    return times(times(a, b), inv(times(d, c)))


def conj(g, a):
    return times(times(g, a), inv(g))


def finite_algebra():
    """Right cosets and central extraction in S3 x C2 with non-normal H."""
    assert any(conj(u, SWAP) not in H for u in GROUP)
    assert set(CENTER) == {h for h in H if all(times(h, u) == times(u, h) for u in GROUP)}
    assert len({conj(u, SWAP) for u in GROUP}) == 3
    random = Random(97)
    counts = Counter()
    for _ in range(20):
        field = random.choices(GROUP, k=4)
        gauges = random.choices(GROUP, k=4)
        src, dst = (0, 1, 3, 0), (1, 2, 2, 3)
        transformed = [times(times(gauges[x], u), inv(gauges[y]))
                       for x, u, y in zip(src, field, dst)]
        direct = Counter()
        reduced = Counter()
        for labels in product(H, repeat=4):
            full = word(*(times(u, h) for u, h in zip(field, labels)))
            direct[full] += 1
            labeled = word(*(times(u, h) for u, h in zip(transformed, labels)))
            terminal = word(*(times(u, conj(inv(gauges[y]), h))
                              for u, h, y in zip(field, labels, dst)))
            assert labeled == conj(gauges[0], terminal)
            source = word(*(times(u, conj(inv(gauges[x]), h))
                            for u, h, x in zip(field, labels, src)))
            counts["terminal"] += 1
            counts["wrong source"] += terminal != source
        for reps in product(REPS, repeat=4):
            discrete = word(*(times(u, h) for u, h in zip(field, reps)))
            for eta in CENTER:
                reduced[times(eta, discrete)] += len(CENTER)**3
        assert direct == reduced
        counts["central collapse"] += 1
    assert counts["wrong source"] > 0
    return counts


def marked(n, connected):
    """Two cyclic chains with the same probabilities at corresponding sites.

    On a chain bond, the weight is 1+X with X a positive integer depending
    on both endpoints.  Each binary site has probability p_i/7 of one.
    State and activation sums below are unnormalized integers.  A projected
    bond support missing at least one bond lifts as two disjoint paths even
    when an active component crosses the seam.  Its law of the pair (2M,T)
    must be identical in either geometry.  The covered ring and two rings
    need not agree when all projected bonds are present.
    """
    total = 2*n
    index = range(total)
    p = (2, 4, 3, 1)[:n] * 2
    nxt = [(i+1) % total if connected else (i//n)*n+(i+1) % n for i in index]
    masks = []
    for mask in range(1 << total):
        active = [i for i in index if (mask >> i) & 1]
        touched = set(active) | {nxt[i] for i in active}
        masks.append((active, touched, len({i % n for i in active}) < n))
    small, whole = Counter(), Counter()
    direct = [0]*(n+2)
    trunc = [0]*(n+2)
    for state in product((0, 1), repeat=total):
        prior = prod(p[i] if state[i] else 7-p[i] for i in index)
        centered = tuple(7*state[i]-p[i] for i in index)
        x = [1 + (2+i % n)*int(state[i] == state[nxt[i]]) for i in index]
        unmarked = prior * prod(1+u for u in x)
        raw = (1, *(centered[i]+centered[n+i] for i in range(n)),
               sum(centered[i]*centered[n+i] for i in range(n)))
        direct = [a+unmarked*b for a, b in zip(direct, raw)]
        for active, touched, local in masks:
            weight = prior * prod(x[i] for i in active)
            j = tuple(centered[i] if i in touched else 0 for i in index)
            key = (1, *(j[i]+j[n+i] for i in range(n)),
                   sum(j[i]*j[n+i] for i in range(n)))
            if local:
                small[key] += weight
            whole[key] += weight
            trunc = [a+weight*b for a, b in zip(trunc, key)]
    assert trunc == direct
    normalization, *moments = direct
    means = tuple(Fraction(x, 2*normalization) for x in moments[:-1])
    cross = Fraction(moments[-1], normalization)
    return small, whole, means, cross


def coupling():
    counts = Counter()
    for n in (3, 4):
        p, a, m1, t1 = marked(n, False)
        q, b, m2, t2 = marked(n, True)
        assert p == q
        assert a != b and sum(a.values()) != sum(b.values())
        assert t1 == sum(x*x for x in m1)
        cov = t2-sum(x*x for x in m2)
        assert cov > 0 and m1 != m2
        correction = sum(u*u-v*v for u, v in zip(m1, m2))
        assert cov == t2-t1+correction
        assert cov != t2-t1-correction
        counts["local histogram bins"] += len(p)
        counts["marked states"] += 2*(1 << (4*n))
        counts["wrong covariance signs"] += 1
        counts["global histogram mismatches"] += 1
    return counts


def forest_taylor():
    """A three-edge path of gauge variables is Haar, a whole cycle is not."""
    result = Counter()
    for states in product((0, 1), repeat=3):
        spins = (0,) + states
        values = tuple(spins[i] ^ spins[(i+1) % 4] for i in range(4))
        result[values] += 1
    assert all(sum(k) % 2 == 0 for k in result)
    for omitted in range(4):
        reduced = {k[:omitted] + k[omitted+1:] for k in result}
        assert len(reduced) == 8
    # Tilt three distinct neighbors by (1+t*(-1)^link).  Constant and
    # first two powers give zero raw centered expectation.  The third
    # power sees the product around the closed loop.
    coeffs = [0]*4
    for row, count in result.items():
        for mask in range(8):
            exponent = row[0] + sum(row[j+1] for j in range(3) if mask >> j & 1)
            coeffs[bin(mask).count("1")] += count*(-1)**exponent
    assert coeffs == [0, 0, 0, 8]
    return coeffs


if __name__ == "__main__":
    print("finite group algebra", sorted(finite_algebra().items()))
    print("cyclic positive model", sorted(coupling().items()))
    print("forest expansion coefficients", forest_taylor())
