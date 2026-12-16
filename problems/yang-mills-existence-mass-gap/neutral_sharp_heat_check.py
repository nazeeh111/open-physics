"""Exact scalar and floating SU(2) controls for short-circle heat comparisons."""
from itertools import product
from fractions import Fraction as Q
from math import atan2, cos, sin, sqrt
from random import Random


def mul(u, v):
    a, b, c, d = u
    x, y, z, w = v
    return (a*x-b*y-c*z-d*w, a*y+b*x+c*w-d*z,
            a*z-b*w+c*x+d*y, a*w+b*z-c*y+d*x)


def inv(u):
    a, b, c, d = u
    return (a, -b, -c, -d)


def power(u, t):
    a, *v = u
    n = sqrt(sum(x*x for x in v))
    assert a > 0
    if n == 0:
        return (1., 0., 0., 0.)
    theta = t*atan2(n, a)
    return (cos(theta), *(sin(theta)*x/n for x in v))


def dist2(u, v):
    return sum((x-y)**2 for x, y in zip(u, v))


def sample(rng):
    a = [rng.gauss(0, 1) for _ in range(4)]
    n = sqrt(sum(x*x for x in a))
    return tuple(x/n for x in a)


def run(H, d, rng):
    one = (1., 0., 0., 0.)
    minus = (-1., 0., 0., 0.)
    centers = [minus if i%2 == 0 else one for i in range(d)]
    sites = list(product(range(H), repeat=d))
    directions = range(d)

    def shift(x, i):
        y = list(x)
        y[i] = (x[i]+1) % H
        return tuple(y)

    def seam(x, i):
        return centers[i] if x[i] == H-1 else one

    def energy(U):
        return sum(dist2(mul(U[x, i], U[shift(x, i), j]),
                         mul(U[x, j], U[shift(x, j), i]))
                   for x in sites for i in directions for j in range(i))

    def loop(U, x, i):
        p = one
        for _ in range(H):
            p = mul(p, U[x, i])
            x = shift(x, i)
        return p

    gauge = {x: sample(rng) for x in sites}
    U = {}
    for x in sites:
        for i in directions:
            g = sample(rng)
            g = (abs(g[0]), *g[1:])
            h = mul(power(g, H**-5), seam(x, i))
            U[x, i] = mul(mul(gauge[x], h), inv(gauge[shift(x, i)]))
    bad = 0
    for i in directions:
        eps = energy(U)
        L = {x: mul(loop(U, x, i), inv(centers[i])) for x in sites}
        for s in (0.25, 0.5, 0.75, 1.):
            V = U.copy()
            wrong = U.copy()
            for x in sites:
                a = power(L[x], -s/H)
                V[x, i] = mul(a, U[x, i])
                wrong[x, i] = mul(U[x, i], a)
            assert energy(V) <= 25*eps
        assert max(dist2(loop(V, x, i), centers[i]) for x in sites) < 1e-22
        assert max(dist2(loop(wrong, x, i), centers[i]) for x in sites) > 1e-18
        bad += 1
        U = V
    for x in sites:
        for i in directions:
            assert dist2(loop(U, x, i), centers[i]) < 1e-22
            U[x, i] = mul(inv(seam(x, i)), U[x, i])
            # The seam is removed only on the final link along the axis.
            # No later site starts in that coordinate line after the seam.
    assert max(dist2(loop(U, x, i), one) for x in sites for i in directions) < 1e-22

    def tree(points, axes):
        if not axes:
            return {x: one for x in points}
        i, *other = axes

        def cost(t):
            return sum(dist2(mul(U[x, k], U[shift(x, k), j]),
                             mul(U[x, j], U[shift(x, j), k]))
                       for x in points if x[i] == t for k in other for j in other if j < k)

        t = min(range(H), key=cost)
        base = [x for x in points if x[i] == t]
        g = tree(base, other)
        for x in base:
            for _ in range(H-1):
                y = shift(x, i)
                g[y] = mul(g[x], U[x, i])
                x = y
        return g

    g = tree(sites, list(directions))
    X = [dist2(mul(mul(g[x], U[x, i]), inv(g[shift(x, i)])), one)
         for x in sites for i in directions]
    E = energy(U)
    assert max(X) <= 100*H*E
    assert sum(X) <= 100*H*H*E
    assert sum(a*a for a in X) <= 10000*H**3*E**2
    return bad


def scalar():
    n = 0
    for a in range(2, 10):
        sigma = Q(1, a**3)
        for H in range(a, 2*a+1):
            b = sigma+Q(1, H**2)
            tau = sigma*b
            assert tau <= sigma
            assert b/tau == 1/sigma
            assert tau*b*b <= 8*sigma**3
            p = sigma
            delta = p**2
            mark = 1-delta+delta*p
            assert mark >= 1-p
            assert (1-p)*(1-delta) <= mark
            for k in range(2, 10):
                assert p*mark**(k-1) > p**k
            n += 1
    assert Q(3, 4)**2-Q(1, 4)**2 == Q(1, 2)
    return n


if __name__ == "__main__":
    rng = Random(901735)
    cases = sum(run(H, d, rng) for H in (4, 5, 7) for d in (2, 3))
    print(f"{scalar()} exact tube/mark scales, {cases} center contractions and wrong-side rejections")
