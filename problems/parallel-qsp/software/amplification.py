#!/usr/bin/env python3
"""Exact unrestricted word bounds for the cubic filter, including square-root prices.

This audit uses no optimization or factorization code. The analytic argument
for large depth is in the paper. Here the coefficient arrays live in the
basis 1, sqrt(2), sqrt(3), sqrt(5), sqrt(6), sqrt(7).
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, isqrt

RAD = (1, 2, 3, 5, 6, 7)
CHI = [(1, 0, 0, 0, 0, 0), (-1, 2, 0, 0, 0, 0), (-1, 0, -2, 0, 0, 0),
       (-5, 0, 0, 0, 0, 0), (-1, 0, 0, 2, 0, 0), (-5, -2, 4, 0, 0, 0),
       (-1, 0, 0, 0, 0, 2)]
MIX = {(): 1286, (1,): 18396, (2,): -1737, (2, 3): -144, (3,): -1868,
       (4,): 450, (6,): 1}


def test(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def bracket(v):
    u = 10**14
    lo = hi = Q(0)
    for x, a in zip(v, RAD):
        t = isqrt(a*u*u)
        p, q = Q(x*t, u), Q(x*(t+(t*t != a*u*u)), u)
        lo += min(p, q)
        hi += max(p, q)
    return lo, hi


def price(d):
    return tuple(Q(2 if d == 3 else 1) if a == (1 if d == 3 else d+1) else Q(0)
                 for a in RAD)


def word_coefficients(word):
    """Distribution of the absolute difference of two independent subset sums."""
    sums = [0]
    for a in word:
        sums += [x+a for x in sums]
    counts = [0]*(sum(word)+1)
    for x in sums:
        for y in sums:
            counts[abs(x-y)] += 1
    return [Q(c, len(sums)**2) for c in counts]


def functional(coeffs):
    return tuple(sum(x*y for x, y in zip(coeffs, col)) for col in zip(*CHI))


def words(cap):
    def bin_words(room, lower):
        yield ()
        for v in range(lower, room+1):
            for rest in bin_words(room-v, v):
                yield (v,)+rest
    return {tuple(sorted(a+b)) for a, b in combinations_with_replacement(bin_words(cap, 1), 2)}


def audit():
    # All weights and identities on the proposed common optimal support.
    expanded = [Q(0)]*7
    for w, a in MIX.items():
        c = word_coefficients(w)
        for j, x in enumerate(c):
            expanded[j] += a*x/16384
        test(tuple((1 if a > 0 else -1)*x for x in functional(c)) == price(max(w, default=0)),
             "lack of signed tightness")
    # Independent power-to-Chebyshev expansion of x^4(3-x^2)^4/16.
    for j in range(7):
        v = sum(Q(comb(4, i)*3**(4-i)*(-1)**i*comb(4+2*i, 2+i-j),
                  16*2**(4+2*i)) for i in range(5) if 2+i >= j)
        test((1+(j > 0))*v == expanded[j], "wrong identity")
    norm = Q(sum(map(abs, MIX.values())), 16384)
    test(1-4*sum(expanded[2:4]) == norm == Q(11941, 8192), "unweighted price")
    net = functional(expanded)
    test(net == tuple(Q(x, 16384) for x in (5310, 18396, 1737, 450, 0, 1)),
         "weighted price")
    # Large-depth hypotheses for the analytic argument.
    v = bracket(CHI[5])
    test(Q(-23, 25) <= v[0] <= v[1] < 0 and Q(66, 25)**2 < 7, "large-depth bound")
    seen = set()
    table = []
    for d in range(6):
        new = words(d)-seen
        tight = []
        worst = None
        for w in sorted(new):
            c = word_coefficients(w)
            test(sum(c[2:4]) <= Q(1, 2) and sum(c[j] for j in (1, 4, 6) if j < len(c))
                 <= Q(1, 2), "sum-free mass")
            v = functional(c)
            for sign in (-1, 1):
                gap = tuple(p-sign*q for p, q in zip(price(d), v))
                if not any(gap):
                    tight.append(w)
                    break
                b = bracket(gap)[0]
                test(b > 0, "weighted dual")
                worst = b if worst is None else min(worst, b)
        seen.update(new)
        table.append((len(new), len(tight), worst))
    return norm, tuple(x*x for x in bracket(net)), table


if __name__ == "__main__":
    a, net, table = audit()
    print("Amplitude", a, "weighted cost", *net)
    print("Depth | new words | tight | lower bound on other positive gaps (display)")
    for d, (n, t, gap) in enumerate(table):
        print(d, n, t, float(gap) if gap else "-")
