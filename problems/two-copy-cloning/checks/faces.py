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
    scalar_checks()
    for d in [2, 3, 4, 7]:
        for a, b in [(F(2), F(1, 3)), (F(3, 4), F(3, 4)),
                     (F(1, d), F(1, d) + F(1, 1000)), (F(7, 12), F(17, 19))]:
            print("dimension", d, "a", a, "b", b, "value", gram_check(d, a, b))
    print("All projection, encoding, score and bracket checks passed.")


if __name__ == "__main__":
    main()
