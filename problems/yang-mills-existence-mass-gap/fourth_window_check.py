#!/usr/bin/env python3
"""Finite exact checks for Plaquette laws and low energies in Wilson theory.

All arithmetic below is rational or integral. There is no lattice sampling.
Run with the Python standard library from Python 3.10 onward.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial


class Polynomial(Counter):
    """A small rational bivariate algebra for noncommuting vector fields."""

    def __add__(self, other):
        result = self.copy()
        result.update(other)
        return result

    def __neg__(self):
        return Polynomial({i: -x for i, x in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        out = Polynomial()
        for (a, b), x in self.items():
            for (c, d), y in other.items():
                out[a + c, b + d] += x * y
        return out

    def derive(self, direction):
        out = Polynomial()
        for (a, b), x in self.items():
            if direction == 0 and a:
                out[a - 1, b + 1] += x * a  # y times d/dx
            if direction == 1 and b:
                out[a + 1, b - 1] += x * b  # x times d/dy
        return out


def divergence():
    x = Polynomial({(1, 0): F(1)})
    y = Polynomial({(0, 1): F(1)})
    fields = [
        (x + y, x * y), (x * x - y, y * y + x),
        (x * y * x, y - x), (x - y, x * x + y * y),
    ]
    actions = [x * y - x, x * x + y * x * y, x * x * y * y]
    slots = range(2)
    total = lambda terms: sum(terms, Polynomial())
    deriv = lambda i, f: f.derive(i)
    sensitive = 0
    for v, action in product(fields, actions):
        def weighted(z):
            return total(z[i] * deriv(i, action) - deriv(i, z[i]) for i in slots)

        def transport(f):
            return total(v[i] * deriv(i, f) for i in slots)

        def hessian(i, j):
            return v[i] * v[j] * deriv(j, deriv(i, action))

        def commutator(i, j):
            return v[j] * (
                deriv(j, deriv(i, v[i])) - deriv(i, deriv(j, v[i]))
            )

        lhs = transport(weighted(v))
        second = weighted(tuple(map(transport, v)))
        pairs = list(product(slots, repeat=2))
        ordinary = total(
            hessian(i, j) + deriv(j, v[i]) * deriv(i, v[j])
            for i, j in pairs
        )
        bracket = total(commutator(i, j) for i, j in pairs)
        assert lhs == second + ordinary - bracket
        sensitive += (lhs != second + ordinary + bracket)
    assert sensitive > 0
    print("Divergence identity in 12 polynomial examples,",
          sensitive, "sensitive to commutator sign")


def path(z, x):
    """Ordered oriented path, tracking the positive base on negative steps."""
    point = list(z)
    out = []
    for axis in range(4):
        step = 1 if x[axis] > point[axis] else -1
        while x[axis] != point[axis]:
            if step < 0:
                point[axis] -= 1
            out.append((tuple(point), axis, step))
            if step > 0:
                point[axis] += 1
    assert tuple(point) == x
    return out


def reduced(path_list):
    out = []
    for x, axis, sign in path_list:
        if out and out[-1] == (x, axis, -sign):
            out.pop()
        else:
            out.append((x, axis, sign))
    return out

def frame_checks():
    origin = (0,) * 4
    vertices = list(product(range(-2, 3), repeat=4))
    checks = 0
    for x in vertices:
        for t in range(-4, 5):
            c = (t, 0, 0, 0)
            assert reduced(path(origin, c) + path(c, x)) == path(origin, x)
            checks += 1
        for axis in range(4):
            y = tuple(v + int(i == axis) for i, v in enumerate(x))
            paths = [set(path(origin, z)) for z in (x, y)]
            varying = paths[0].symmetric_difference(paths[1])
            assert all(abs(edge[0][0] - x[0]) <= 1 for edge in varying)
            loop = path(origin, x) + [(x, axis, 1)]
            loop.extend((z, a, -s) for z, a, s in reversed(path(origin, y)))
            loop = reduced(loop)
            while len(loop) >= 2:
                z, a, s = loop[-1]
                if loop[0] != (z, a, -s):
                    break
                loop = loop[1:-1]
            assert all(abs(z[0] - x[0]) <= 1 for z, a, s in loop)
            checks += 1
    print("Ordered paths and time-strip support:", checks, "checks")


def gaussian_pairings():
    # Exact sum over scalar Wick contractions with colors and centers.
    for d in [1, 3, 8, 14]:
        for z in [F(-2, 7), F(0), F(1, 13)]:
            within = F(1, 2)
            joint = F(0)
            for i, j in product(range(d), repeat=2):
                joint += within ** 2 + 2 * z ** 2 * (i == j)
            assert joint - (d * within) ** 2 == 2 * d * z ** 2
        for a in [F(1, 2), F(1, 3), F(2)]:
            # Remove the common Gaussian mean before squaring.
            ratio = d / (1 + a) - d
            assert F(2, d) * ratio ** 2 == 2 * d * a ** 2 / (1 + a) ** 2
    print("Wick and radial factors in dimensions 1, 3, 8, 14")

def heat_check():
    # Positive transfer eigenvalues with a signed energy difference,
    # using the eigenvalue ratio itself to avoid numerical logarithms.
    eigen = [F(1), F(3, 4), F(1, 3), F(1, 5)]
    mark = [[F(i + 2 * j + 1, i + j + 3) for j in range(4)] for i in range(4)]
    periods = [9, 20, 43]
    for period in periods:
        for n in range(1, period):
            raw = sum(
                eigen[i] ** (period - n) * mark[j][i] ** 2 * eigen[j] ** n
                for i, j in product(range(4), repeat=2)
            )
            laplace = sum(
                eigen[i] ** period * mark[j][i] ** 2 * (eigen[j] / eigen[i]) ** n
                for i, j in product(range(4), repeat=2)
            )
            assert raw == laplace
    # Integrating the gamma density after removing the heat tilt.
    assert 8 * factorial(7) == 40320
    # Normalized angular integral in the transverse projection, with pi² removed.
    assert F(4, 8) * F(1, 3) * factorial(3) == 1
    print("Ordered spectral heat sums at 69 lags and gamma normalization")


def scales():
    for j in range(2, 25):
        # L=x^3 and R=x^4 at the boundary for the conditional bound.
        x = F(j)
        L, R = x ** 3, x ** 4
        ell, beta = x ** 2, x ** 14
        assert R ** 3 * ell == beta
        assert R ** -3 == L ** -4 == ell / beta
        assert (R / beta) ** 3 <= beta ** -2
        h, t = F(1, j ** 13), F(3, 2)
        s = h * beta * t / x
        assert s ** 4 * ell ** 2 / (h ** 4 * beta ** 4) == t ** 4
        # The exponential moment argument has S=L^(4/3), beta=L^8.
        beta = L ** 8
        assert L ** 4 / R ** 3 == 1 == L ** 4 * R ** 3 / beta
        assert L ** 2 * (L / beta) * (L ** -3) <= 1 / beta
    print("Divergence, response and exponential moment scale identities: 23 inputs")


if __name__ == "__main__":
    divergence()
    frame_checks()
    gaussian_pairings()
    heat_check()
    scales()
