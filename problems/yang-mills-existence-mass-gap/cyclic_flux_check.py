#!/usr/bin/env python3
"""Independent finite checks of the arithmetic in cyclic-flux.tex.

All character calculations are exact. The group list is small enough
to enumerate every candidate with the stated mass and nonconstant
spectrum. These checks do not evaluate a continuum thermal trace.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod


def sign(a, b):
    """Sign of a+b sqrt(3) for integral a,b."""
    if b == 0:
        return (a > 0)-(a < 0)
    if a == 0 or (a > 0) == (b > 0):
        return (b > 0)-(b < 0)
    s = a*a-3*b*b
    assert s != 0
    return (1 if s > 0 else -1)*(1 if a > 0 else -1)


def scalar(groups):
    # Doubled real parts of successive 12-th roots of unity in the basis 1,sqrt(3).
    table = [(2, 0), (0, 1), (1, 0), (0, 0), (-1, 0), (0, -1),
             (-2, 0), (0, -1), (-1, 0), (0, 0), (1, 0), (0, 1)]
    assert all(12 % p == 0 for p in groups)
    points = list(product(*map(range, groups)))
    n = len(points)
    pairs = []
    for x in points:
        y = tuple(-j % m for j, m in zip(x, groups))
        if x <= y:
            pairs.append((x, 1 if x == y else 2))

    frequencies = []
    for v in points:
        weight = prod(m//gcd(j, m) for j, m in zip(v, groups))
        coefs = []
        for x, size in pairs:
            k = sum(i*j*(12//m) for i, j, m in zip(v, x, groups)) % 12
            a, b = table[k]
            coefs.append((a*size, b*size))
        frequencies.append((v, weight, coefs))
    exact = admissible = sharp = 0
    def visit(path, mass, remaining):
        nonlocal exact, admissible, sharp
        if len(path) < len(pairs):
            step = pairs[len(path)][1]
            cap = min(remaining//step, path[0] if path else remaining//step)
            for value in range(int(not path), cap+1):
                visit(path+[value], mass+step*value, remaining-step*value)
            return
        exact += 1
        high = 0
        for _, weight, coef in frequencies:
            a = sum(v*c for v, (c, _) in zip(path, coef))
            b = sum(v*c for v, (_, c) in zip(path, coef))
            if sign(a, b) < 0:
                return
            if a or b:
                high = max(high, weight)
        if high < 2 or 2*mass*high >= 3*n:
            return
        admissible += 1
        sharp += mass*high == n
        assert path[0] == 1
        occupied = set()
        for z, (x, _) in zip(path, pairs):
            if z:
                assert z == 1
                occupied.add(x)
                occupied.add(tuple(-j % m for j, m in zip(x, groups)))
        assert all(tuple((i+j) % m for i, j, m in zip(x, y, groups)) in occupied
                   for x in occupied for y in occupied)

    # For nonconstant Fourier support, W≥2 and S<3N/4.
    visit([], 0, (3*n-1)//4)
    assert sharp and admissible >= sharp
    return exact, admissible, sharp


def primitive(p, exponent, valuation):
    if exponent <= valuation:
        return F(1)
    if exponent == valuation+1:
        return F(-1, p-1)
    return F(0)


def factors(p):
    candidates = set()
    for i, j, v in product(range(3), repeat=3):
        hi = max(i, j)
        drop = int(i == j and i and p <= 3)
        candidates.add((primitive(p, i, v), primitive(p, j, v),
                        primitive(p, hi, v), primitive(p, hi-drop, v),
                        (i != j and p <= 3)))
    return candidates


def reduced_vectors():
    seen = {(F(1), F(1), F(1), F(1), False)}
    checks = uncorrected = 0
    for p in (2, 2, 2, 3, 3, 3, 5, 7):
        next_layer = set()
        for (a, b, c, d, old), (u, v, w, z, new) in product(seen, factors(p)):
            x, y, s, t = a*u, b*v, c*w, d*z
            checks += 1
            uncorrected += x+y-s > 1
            assert x+y-t <= 1
            if not (old or new):
                assert x+y-s <= 1
            next_layer.add((x, y, s, t, old or new))
        seen = next_layer
    assert uncorrected
    return checks, uncorrected


def controls():
    # Signed integer-valued function, nonnegative spectrum, touching 3D/2.
    h = {x: 2-sum(x) for x in product(range(2), repeat=3)}
    assert h[0, 0, 0] == 2 and sum(map(abs, h.values())) == 6
    for v in h:
        a = sum(y*(-1)**sum(i*j for i, j in zip(v, x)) for x, y in h.items())
        assert a == (4 if sum(v) <= 1 else 0)
    # Arithmetically tight rotation and majorization constants.
    values = [F(-1, 2), F(-1, 4), F(-1, 6), F(-1, 10), F(0), F(1)]
    assert max(abs(x)*(1-y/2)+abs(y)*(1-x/2)
               for x, y in product(values, repeat=2)) == F(3, 2)
    for p in (3, 5, 7, 11, 13, 17, 19):
        for x in (-F(1, p-1), F(0), F(1)):
            assert abs(x) <= F(2, p)+(1-F(2, p))*x <= 1

    # The 4:5 exception needs a third order vector. Test the complete
    # reduced-integer argument at one coordinate without floating point.
    cases = special = 0
    for d in range(1, 160):
        candidates = range((2*d+2)//3, (4*d+2)//3)
        for r, t in product(candidates, repeat=2):
            if r == t:
                continue
            nu = r*t//gcd(r, t)
            a, b = nu//r, nu//t
            diff2 = a*b % 2 == 0
            diff3 = a*b % 3 == 0
            if not (diff2 or diff3):
                continue
            cases += 1
            nuprime = nu
            if not diff2 and nu % 2 == 0:
                nuprime //= 2
            if not diff3 and nu % 3 == 0:
                nuprime //= 3
            if 3*nuprime >= 4*d:
                continue
            assert {a, b} == {4, 5}
            special += 1
            for c in (u for u in candidates if u % nuprime == 0):
                assert 3*c == nu
                v = nu//4
                assert c*v//gcd(c, v) == nu and 3*nu >= 4*d
    assert special
    return cases, special


if __name__ == "__main__":
    groups = [(2, 3), (2, 2, 3), (3, 3), (2, 4), (4, 3), (2, 6), (3, 6)]
    print("symmetric mass lists, accepted, support equality",
          tuple(map(sum, zip(*(scalar(g) for g in groups)))))
    print("Ramanujan comparisons, failures before reduction", reduced_vectors())
    print("order pairs, exceptional pairs", controls())
