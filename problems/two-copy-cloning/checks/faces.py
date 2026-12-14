#!/usr/bin/env python3
"""Exact checks for the weighted three-question construction in faces.tex.

Run python3 -IB checks/faces.py. No numerical eigensolver or external data.
A key is (R1, R2, Alice, Bob1, Bob2, Bob3). Unnormalized Bell strings
remove the square roots from all five six-register vectors.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def add(*terms):
    out = defaultdict(F)
    for c, v in terms:
        for i, x in v.items():
            out[i] += c * x
    return {i: x for i, x in out.items() if x}


def dot(v, w):
    return sum(x * w.get(i, 0) for i, x in v.items())


def bell(d, v, i, j):
    """Normalized maximally entangled projection on two given slots."""
    out = defaultdict(F)
    for k, x in v.items():
        if k[i] == k[j]:
            for a in range(d):
                u = list(k)
                u[i] = u[j] = a
                out[tuple(u)] += F(x, d)
    return dict(out)


def decode_columns(d, t, second):
    """The d columns accepted by one Bob decoding, before normalization."""
    cols = []
    for j in range(d):
        v = defaultdict(F)
        for a in range(d):
            u = (a, j, a)
            w = (j, a, a)
            v[u if second else w] += d * t
            v[w if second else u] += 1
        cols.append(dict(v))
    for i, j in product(range(d), repeat=2):
        expected = d * ((d * t) ** 2 + 1 + 2 * t) if i == j else 0
        assert dot(cols[i], cols[j]) == expected
    return cols


def encoded_bell(d, v, i, columns):
    """Project referee slot i and all Bob slots onto the encoded Bell vector.

    In the construction the two remaining Bob slots are fixed at zero
    after decoding. Restricting to that subspace gives a subprojection
    of the physical success event. This calculation already saturates
    the upper bound.
    """
    size = d * dot(columns[0], columns[0])
    coeffs = defaultdict(F)
    for (r, s, alice, *bob), x in v.items():
        j, other = (r, s) if i == 0 else (s, r)
        coeffs[other, alice] += x * columns[j].get(tuple(bob), 0)
    out = {}
    for (other, alice), t in coeffs.items():
        if not t:
            continue
        for j, col in enumerate(columns):
            r, s = (j, other) if i == 0 else (other, j)
            for bob, x in col.items():
                out[r, s, alice, *bob] = t * x / size
    return out


def gram_check(d, a, b):
    q = F(1, d)
    k = a * b - q**2
    assert a > 0 and b > 0 and k > 0
    c = q**2 * (a + b + 2 * q**2) / k
    weights = [1 / (1 + v) for v in (a, b, c)]
    # At these relative weights the top eigenvalue is 1. All three
    # principal minors of order two in the slack are strictly positive.
    assert min(a * b, a * c, b * c) > q**2
    assert a * b * c - q**2 * (a + b + c) - 2 * q**4 == 0

    z = {(i, j, f, i, j, f): F(1) for i, j, f in product(range(d), repeat=3)}
    p = lambda v: bell(d, v, 0, 2)
    r = lambda v: bell(d, v, 1, 2)
    endpoint = lambda v: bell(d, bell(d, v, 0, 3), 1, 4)
    x = add((b / k, p(z)), (1 / k, p(r(z))))
    y = add((a / k, r(z)), (1 / k, r(p(z))))
    assert p(x) == x and r(y) == y and endpoint(z) == z

    # Independently insert Bob's decoding columns and Alice's one Bell pair.
    first = decode_columns(d, b, True)
    second = decode_columns(d, a, False)
    assert x == {(i, j, i, *u): v / (k * d**2)
                 for i, j in product(range(d), repeat=2)
                 for u, v in first[j].items()}
    assert y == {(i, j, j, *u): v / (k * d**2)
                 for i, j in product(range(d), repeat=2)
                 for u, v in second[i].items()}
    psi = add((1, x), (1, y), (1, z))
    mass = dot(psi, psi)
    assert mass > 0
    terms = [encoded_bell(d, p(psi), 1, first),
             encoded_bell(d, r(psi), 0, second), endpoint(psi)]
    assert terms == [p(psi), r(psi), endpoint(psi)]
    assert encoded_bell(d, x, 1, first) == x
    assert encoded_bell(d, y, 0, second) == y
    assert encoded_bell(d, y, 1, second) != y
    for v, f, w in zip((x, y, z), terms, weights, strict=True):
        assert v == add((w, f))
    assert sum(w * dot(f, f) for f, w in zip(terms, weights, strict=True)) == mass
    # An unpermuted second response would use the wrong referee qudit.
    assert p(y) != y and r(x) != x
    return 1 / sum(weights)


def complex_region(d):
    """Gaussian integer coordinates as pairs of integers, with all roots cleared."""
    def plus(u, v):
        return (u[0]+v[0], u[1]+v[1])

    def times(u, v):
        return (u[0]*v[0]-u[1]*v[1], u[0]*v[1]+u[1]*v[0])

    def scale(a, u):
        return (a*u[0], a*u[1])

    def abs2(x):
        return x[0]**2+x[1]**2

    def inner(u, v):
        s = (0, 0)
        for i, (a, b) in u.items():
            s = plus(s, times((a, -b), v.get(i, (0, 0))))
        return s

    def squared(u):
        return sum(map(abs2, u.values()))

    def transfer(x, i, j):
        # D times a Bell projection, in the input coordinates.
        out = defaultdict(lambda: (0, 0))
        for k, c in x.items():
            if k[i] == k[j]:
                for l in range(d):
                    u = list(k)
                    u[i] = u[j] = l
                    out[tuple(u)] = plus(out[tuple(u)], c)
        return dict(out)

    def make(coeffs):
        # The third direction has 1/D the squared norm of u and v in this scale.
        h = defaultdict(lambda: (0, 0))
        a, b, c = coeffs
        for i, j in product(range(d), repeat=2):
            for f in range(d):
                p = (i, j, i, f, j, f)
                r = (i, j, i, j, f, f)
                h[p] = plus(h[p], a)
                h[r] = plus(h[r], b)
            p = (i, j, i, (j+1) % d, (j+1) % d, j)
            h[p] = plus(h[p], c)
        return {k: v for k, v in h.items() if abs2(v)}

    def columns(x, slot):
        parts = [{} for j in range(d)]
        for (i, j, a, *u), value in x.items():
            if slot == 1:
                assert i == a
                if i == 0:
                    parts[j][tuple(u)] = value
            else:
                assert j == a
                if j == 0:
                    parts[i][tuple(u)] = value
        assert squared(parts[0]) > 0
        for i, j in product(range(d), repeat=2):
            assert inner(parts[i], parts[j]) == (squared(parts[0]) * (i == j), 0)
        return parts

    z = {(i, j, f, i, j, f): (1, 0) for i, j, f in product(range(d), repeat=3)}
    u = transfer(z, 0, 2)
    v = transfer(transfer(z, 1, 2), 0, 2)
    assert inner(u, v) == (d**2, 0)
    x = make([(2, 1), (-1, 2), (3, 0)])
    y0 = make([(1, -3), (2, 2), (0, 1)])
    y = transfer(y0, 1, 2)
    assert columns(y, 0) == columns(y0, 1)
    columns(x, 1)
    assert squared(y) == squared(y0)
    assert inner(x, u) == scale(d, inner(x, z))
    assert inner(y0, v) == scale(d, inner(y, z))
    assert inner(x, y0) == scale(d, inner(x, y))

    # Check the *joint* column isometry needed for several vectors.
    # Use two flag levels, all six independent column directions,
    # a dependent complex linear combination and a zero vector.
    one, zero = (1, 0), (0, 0)

    def flag(h, k):
        return {i+(k,): t for i, t in h.items()}

    def combine(*terms):
        out = defaultdict(lambda: zero)
        for c, h in terms:
            for k, t in h.items():
                out[k] = plus(out[k], times(c, t))
        return {i: v for i, v in out.items() if v != zero}

    family = [flag(h, k) for k in range(2) for h in
              (u, v, make((zero, zero, one)))]
    family.append(combine(((2, 1), family[0]), ((-2, 3), family[4]),
                          ((1, -1), family[5])))
    cols = [columns(h, 1) for h in family]
    for l, h in enumerate(family):
        assert columns(transfer(h, 1, 2), 0) == cols[l]
        for r, g in enumerate(family):
            for i, j in product(range(d), repeat=2):
                overlap = inner(cols[l][i], cols[r][j])
                assert scale(d*d, overlap) == (inner(h, g) if i == j else zero)
    xs, ys = family[::2] + [{}], family[1::2] + [family[6]]
    zs = [flag(z, 0), flag(z, 1),
          combine(((2, -3), flag(z, 0)), ((0, 1), flag(z, 1))), {}]
    us = [transfer(t, 0, 2) for t in zs]
    vs = [transfer(transfer(t, 1, 2), 0, 2) for t in zs]
    decoded = [transfer(t, 1, 2) for t in ys]
    for source, target in [(us, zs), (vs, zs), (decoded, ys)]:
        for i, j in product(range(len(source)), repeat=2):
            assert inner(source[i], source[j]) == inner(target[i], target[j])
    for i, j in product(range(len(zs)), repeat=2):
        assert scale(d, inner(us[i], vs[j])) == inner(zs[i], zs[j])
    for f in xs:
        for i, t in enumerate(zs):
            assert inner(f, us[i]) == scale(d, inner(f, t))
        for j, g in enumerate(ys):
            assert inner(f, g) == scale(d, inner(f, decoded[j]))
    for i, g in enumerate(ys):
        for j, t in enumerate(zs):
            assert inner(g, vs[j]) == scale(d, inner(decoded[i], t))

    # Check the disk test from the actual complex overlaps, after
    # multiplying the distance by ||x|| ||y||^2 ||z||.
    a, b, c = map(squared, [x, y, z])
    xz, xy, yz = inner(x, z), inner(x, y), inner(y, z)
    distance = abs2(plus(scale(b, xz), scale(-d**2, times(xy, yz))))
    r2 = (1-F(1, d**2)) * (a*c-d**2*abs2(xz))*b**2
    s2 = (a*b-d**2*abs2(xy)) * (b*c-d**2*abs2(yz))
    assert min(r2, s2) >= 0
    assert max(0, distance-r2-s2)**2 <= 4*r2*s2


def common_obstruction(d):
    """Each endpoint direction works alone. These two cannot work together."""
    q = F(1, d)
    assert 1-2*q*q > 0          # smaller Schur eigenvalue
    assert q*q <= 1-q*q         # disk test for every unit combination
    m = [[1, 1, 0, 0], [1, 1, q, 0], [0, q, 1, 1], [0, 0, 1, 1]]
    # The two unspecified pairs vanish from the dual pairing regardless
    # of their actual values. Columns are in order u1, X, Y, v2.
    t = [[1, -1, 0, q/2], [0, q/2, -1, 1]]
    w = [[sum(row[i]*row[j] for row in t) for j in range(4)] for i in range(4)]
    assert w[0][2] == w[1][3] == 0
    assert sum(w[i][j]*m[j][i] for i, j in product(range(4), repeat=2)) == -q*q/2


def signed_example():
    # Qubit example in Section 5. The two endpoints are z and a spectator.
    # The mixed-to-z overlaps have opposite signs and modulus sqrt(3)/4.
    m, u2 = F(1, 2), F(3, 16)
    assert 1-m*m-2*u2-2*m*u2 == F(3, 16)
    assert 4*u2 == F(3, 4)
    # a^2 = b^2 = 3/4 and c = 1. The second disk is a point.
    p = 4*u2
    assert (1+m)**2*p > (1-m*m)*(1-p)
    # With the same magnitudes and matching signs, the disks touch.
    assert (1-m)**2*p == (1-m*m)*(1-p)


def scalar_checks():
    # Bracket the uniform face value and the four-question comparison.
    def face(x):
        t = 3 * x - 1
        return 8 * t**3 - 6 * t - 1

    def four(x):
        s = 16 * x - 4
        return s**3 - s**2 - 20 * s - 12

    for f, lo in [(face, 646564206928636), (four, 577956458392241)]:
        assert f(F(lo, 10**15)) < 0 < f(F(lo + 1, 10**15))


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    scalar_checks()
    signed_example()
    for d in [2, 3, 4, 7]:
        complex_region(d)
        common_obstruction(d)
        for a, b in [(F(2), F(1, 3)), (F(3, 4), F(3, 4)),
                     (F(1, d), F(1, d) + F(1, 1000)), (F(7, 12), F(17, 19))]:
            print("dimension", d, "a", a, "b", b, "value", gram_check(d, a, b))
    print("All projection, encoding, score, disk, joint column, obstruction and bracket checks passed.")


if __name__ == "__main__":
    main()
