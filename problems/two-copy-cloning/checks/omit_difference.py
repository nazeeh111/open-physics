"""Exact failure of the stronger weight comparison off the invariant supports."""
from fractions import Fraction as F


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def line(u):
    return [[F(x*y, dot(u, u)) for y in u] for x in u]


def combination(*args):
    return [[sum(k*a[i][j] for k, a in args) for j in range(4)] for i in range(4)]


def row(x, a):
    return [dot(x, y) for y in zip(*a, strict=True)]


def ip(a, b):
    return sum(dot(x, y) for x, y in zip(a, b, strict=True))


def add(u, v):
    return [x+y for x, y in zip(u, v, strict=True)]


def pair(a, b):
    return combination((1, a), (1, b))


def check():
    e, g = (1, 0, 0, 0), (0, 1, 0, 0)
    f = [F(x, 2) for x in (1, 1, 1, 1)]
    h = [F(x, 2) for x in (1, 1, -1, -1)]
    assert all(dot(a, b) == F(1, 2) for a in (e, g) for b in (f, h))
    p = combination((1, line(e)), (1, line(g)), (1, line((0, 0, 1, 1))))
    u, v = line((-5, 1, 0, 0)), line((1, 5, -1, -1))
    w, z = line((7, 14, -8, -8)), line((128, -72, -7, -7))
    x0 = combination((3, u))
    x1 = combination((3, p), (-3, u), (11, v))
    y1 = combination((14, w))
    y0 = combination((5, p), (-5, w), (-3, z))
    for a, b in ((x0, x1), (y0, y1)):
        assert all(dot(x, y) == 0 for x in a for y in b)
    assert any(row(e, x0)) and any(row(e, x1))
    n = sum(ip(a, a) for a in (x0, x1, y0, y1))
    r = ip(pair(x0, x1), pair(y0, y1))
    a = add(row(e, x0), row(g, x1))
    b = add(row(f, y0), row(h, y1))
    s = F(9, 2)
    d = (s-2)*(s+1)/(2*s)
    assert s*s-4*s-1 > 0
    cost = s*n-4*r-d*dot(add(a, b), add(a, b))
    reduced = s*n-4*r-2*d*(dot(a, a)+dot(b, b))
    assert n == 439 and reduced == -F(2082449357, 4412454228)
    assert cost == F(5745404689, 1357678224)
    print("After subtraction", reduced, "original", cost)


if __name__ == "__main__":
    check()
