"""Verify the local conic example and test the formula on the 31-ray data."""
from itertools import combinations, product
from pathlib import Path
from math import gcd
import json

if not __debug__:
    raise SystemExit("Enable assertions.")

# Coefficients of increasing powers of t.
P = (-1, 0, 1, 0, 1)


def norm(v):
    a = list(v)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def add(*v):
    return norm(sum(a[i] for a in v if i < len(a)) for i in range(max(map(len, v))))


def mul(a, b):
    c = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return norm(c)


def diff(a, b):
    return add(a, tuple(-x for x in b))


def dot(a, b):
    return add(*(mul(x, y) for x, y in zip(a, b)))


def cross(a, b):
    return tuple(diff(mul(a[i], b[j]), mul(a[j], b[i]))
                 for i, j in ((1, 2), (2, 0), (0, 1)))


def remainder(a, f=P, prime=None):
    assert f[-1] == 1
    while len(a) >= len(f):
        a = diff(a, (0,) * (len(a)-len(f)) + tuple(x*a[-1] for x in f))
    return norm(x % prime for x in a) if prime else a


def as_vector(v):
    return tuple(norm((x,)) for x in v)


def conic(a, b, X):
    return diff(mul(dot(a, X), dot(b, X)), mul(dot(a, b), dot(X, X)))


def example():
    # A reducible quartic over F_3 has a monic factor of degree one or two.
    for k in (1, 2):
        for low in product(range(3), repeat=k):
            assert remainder(P, low+(1,), 3)
    assert P[0] < 0 < sum(P)
    # Descartes' rule or strict increase on (0,1) gives uniqueness.
    assert all(x >= 0 for x in P[1:])
    one, t, z0 = (1,), (0, 1), ()
    X, y, z, q, r = (
        (t, (-1,), (1, 0, 1)), (one, t, z0), ((0, -1), one, one),
        ((-1, 0, -1), z0, t), ((1, 0, -1), (0, 2), t))
    assert cross(y, z) == X
    a, b, c, d = map(as_vector, ((0, 0, 1), (0, 1, -1), (0, 1, 0), (0, 1, -2)))
    assert not any(dot(u, v) for u, v in zip((a, b, c, d), (y, z, q, r)))
    assert cross(X, c) == q and cross(X, d) == r
    assert conic(a, b, X) == () and conic(c, d, X) == tuple(-i for i in P)
    assert dot(q, r) == P
    # The three coordinate polynomials are linearly independent, by
    # their distinct degrees, and reduction loses no coefficient.
    assert sorted(map(len, X)) == [1, 2, 3]
    rays = (X, y, z, q, r)
    edges = set()
    for i, j in combinations(range(5), 2):
        u, v = rays[i], rays[j]
        assert any(remainder(a) for a in cross(u, v))
        if not remainder(dot(u, v)):
            edges.add((i, j))
    assert edges == {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4)}
    print("Two bases. Quartic irreducible modulo 3. All ten pairs verified.")


def real_input():
    # Test the parametrisation without polynomial interpolation. For each
    # choice of an axis x of each basis take a=z+x and b=y+x. Their
    # perpendicular planes give the two mates at t=0.
    V = json.loads(Path("cert/upper.json").read_text())["rays"]
    assert len(V) == 31
    def inner(r, s):
        return sum(x*y for x, y in zip(r, s))
    def reduce(v):
        k = gcd(*v)
        return tuple(a//k for a in v)
    def plus(v, w):
        return tuple(x+y for x, y in zip(v, w))
    count = 0
    for B in combinations(V, 3):
        if any(inner(i, j) for i, j in combinations(B, 2)):
            continue
        for i in range(3):
            x, y, z = B[i:] + B[:i]
            a, b = plus(x, z), plus(x, y)
            A, H = as_vector(a), as_vector(b)
            u = cross(A, as_vector(y))
            direction = reduce(tuple(p[0] if p else 0 for p in u))
            Y = tuple(norm((r, s)) for r, s in zip(y, direction))
            Z = cross(H, Y)
            X = cross(Y, Z)
            assert not conic(A, H, X)
            assert not dot(Y, Z) and not dot(X, Y) and not dot(X, Z)
            base = as_vector(tuple(p[0] if p else 0 for p in X))
            assert any(base) and not any(cross(base, as_vector(x)))
            assert sorted(map(len, X))[-1] == 3
            # Use one independent pair of planes for a different conic
            # through x. It must vanish at the original parameter only
            # as an equation, never as a polynomial identity.
            other = conic(as_vector(plus(x, plus(z, z))), H, X)
            assert other and other[0] == 0 and len(other) <= 5
            count += 1
    assert count == 51
    print("Conics tested at all 51 ordered axis choices of 17 real bases.")


if __name__ == "__main__":
    example()
    real_input()
