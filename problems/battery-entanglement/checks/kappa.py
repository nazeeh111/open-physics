"""Odd correction. Run python3.13 -OB -Werror kappa.py with NumPy.

Rational arithmetic checks the proof's scalar comparisons and encloses
the optimizing value. Matrix tests independently evaluate the identities
and inequalities on small Clifford algebras.
"""

from fractions import Fraction as F
from itertools import combinations
from math import atanh, isqrt, log, log2, sqrt

import numpy as np


def less(left, right):
    if not left < right:
        raise AssertionError((left, right))


def scalar_bounds():
    """Check all coefficients in both fourth-moment estimates over the rationals."""
    alpha2 = F(27, 64)
    less(36 * alpha2, F(39, 10) ** 2)
    if F(16, 225) - F(1, 16) != F(31, 3600):
        raise AssertionError("geometric sum")
    r = 36 * F(31, 14400) * (1 + F(7, 8))
    s = 36 * alpha2 / 16 * (1 + F(8, 7))
    if (r, s) != (F(93, 640), F(3645, 1792)):
        raise AssertionError("quadratic interaction")
    less(r, F(7, 48))
    less(s, F(33, 16))

    # Expand the scaled endpoint polynomial and compare all four coefficients.
    cases = [
        (F(3, 4), F(7, 48), 3072, 2220, F(9, 10), 884, -1539, 672),
        (F(9, 16), F(33, 16), 2048, 1480, F(7, 5), 460, -1498, 1225),
    ]
    for d, k, scale, leading, w, a, b, c in cases:
        l0, l1 = 2 * (1 - d), F(5, 4)
        h0, h1, h2 = 1 - d**2, 2 - F(39, 10) * d, 1 - alpha2
        poly = (
            scale * l1 * h2,
            scale * (l0 * h2 + l1 * h1 - k),
            scale * (l0 * h1 + l1 * h0),
            scale * l0 * h0,
        )
        if poly != (leading, a - 2 * leading * w, b + leading * w * w, c):
            raise AssertionError(("endpoint identity", d, poly))
        less(b * b, 4 * a * c)

    # Odd terms and the second real class.
    beta = F(3, 4)
    if alpha2 != 4 * F(3, 4) * F(9, 64):
        raise AssertionError("odd cross term")
    if F(3, 8) + F(3, 4) != 2 * beta**2 or alpha2 + F(9, 64) != beta**2:
        raise AssertionError("odd fourth moment")
    for d, rad in [(F(3, 4), F(1, 4)), (F(9, 16), F(5, 16))]:
        if d * d + 7 * rad * rad != 1:
            raise AssertionError("unit vector")
    a = 2 + 14 * F(1, 4) * F(1, 4) - 3 * beta - F(1, 4)
    b = 2 + 14 * F(5, 16) * F(1, 4) - F(27, 8) * beta
    if (a, b) != (F(3, 8), F(9, 16)) or 4 * a * b != F(9, 8) * beta:
        raise AssertionError("last square")


def root(v):
    scale = 10**36
    a = isqrt(v.numerator * scale**2 // v.denominator)
    return F(a, scale), F(a + 1, scale)


def log_unit(v):
    """Bound ln v by the arctanh series with a geometric remainder."""
    if not 1 <= v <= 2:
        raise AssertionError(v)
    x = (v - 1) / (v + 1)
    n = 34
    s = 2 * sum(x ** (2 * j + 1) / (2 * j + 1) for j in range(n))
    return s, s + 2 * x ** (2 * n + 1) / ((2 * n + 1) * (1 - x**2))


L_LO, L_HI = log_unit(F(2))


def log_two(v):
    if v <= 0:
        raise ValueError("the logarithm requires a positive argument")
    k = 0
    while v < 1:
        v *= 2
        k -= 1
    while v > 2:
        v /= 2
        k += 1
    lo, hi = log_unit(v)
    return k + lo / L_HI, k + hi / L_LO


def value_and_slope(v):
    """Bounds on g(v)-2v and its derivative for 0 < v < 1/2."""
    lo, hi = root(4 * v * (1 - v))
    p, q = (1 + lo) / 2, (1 + hi) / 2
    # The entropy deficit is increasing in the larger sign probability.
    vmin = 1 + p * log_two(p)[0] + (1 - p) * log_two(1 - p)[0] - 2 * v
    vmax = 1 + q * log_two(q)[1] + (1 - q) * log_two(1 - q)[1] - 2 * v
    dmin = (1 - 2 * v) * log_two((1 + lo) / (1 - lo))[0] / hi - 2
    dmax = (1 - 2 * v) * log_two((1 + hi) / (1 - hi))[1] / lo - 2
    return vmin, vmax, dmin, dmax


def bracket():
    a = F("0.294406522187512")
    b = F("0.294406522187514")
    lower, upper, slope_lo, slope_hi = value_and_slope(a)
    less(0, slope_lo)
    less(value_and_slope(b)[3], 0)
    # By concavity the tangent at a is an upper bound throughout [a,b].
    less(F("0.149850166615755"), lower)
    less(upper + slope_hi * (b - a), F("0.149850166615756"))


def g(v):
    p = 0.5 + sqrt(v * (1 - v))
    return 1 + sum(t * log2(t) for t in (p, 1 - p) if t > 0)


def optimum(penalty):
    if penalty >= 2 / log(2):
        return 0.0
    lo, hi = 0.0, 0.5
    for _ in range(53):
        v = (lo + hi) / 2
        r = 2 * sqrt(v * (1 - v))
        if 2 * atanh(r) * (1 - 2 * v) / (log(2) * r) > penalty:
            lo = v
        else:
            hi = v
    return (lo + hi) / 2


def check(actual, expected, name):
    if not np.allclose(actual, expected, atol=2e-9, rtol=2e-9):
        raise AssertionError((name, np.max(abs(actual - expected))))


def bound(actual, upper, name):
    if not actual <= upper + 2e-10:
        raise AssertionError((name, actual, upper))


def inner(x, y):
    return np.vdot(x, y) / len(x)


def norm2(x):
    return inner(x, x).real


def unit(x):
    return x / sqrt(norm2(x))


def fourth(x):
    return norm2(x.conj().T @ x)


def deficit(x):
    vals = np.linalg.svd(x, compute_uv=False) ** 2
    vals = vals[vals > 0]
    return vals @ np.log2(vals) / len(x)


def generators(n):
    """Jordan-Wigner matrices in little-endian order and their chirality."""
    d = 1 << n
    columns = np.arange(d)
    gammas = np.zeros((2 * n, d, d), dtype=complex)
    sign = np.ones(d)
    for j in range(n):
        rows = columns ^ (1 << j)
        gammas[2 * j, rows, columns] = sign
        sign *= 1 - 2 * ((columns >> j) & 1)
        gammas[2 * j + 1, rows, columns] = 1j * sign
    return gammas, np.diag(sign)


class Clifford:
    def __init__(self, n):
        self.d = 1 << n
        self.m = 2 * n
        self.gamma, self.parity = generators(n)
        self.identity = np.eye(self.d, dtype=complex)
        words, degrees = [], []
        for k in range(self.m + 1):
            for indices in combinations(range(self.m), k):
                word = 1j ** (k * (k - 1) // 2) * self.identity
                for j in indices:
                    word = word @ self.gamma[j]
                words.append(word.ravel())
                degrees.append(k)
        self.words = np.array(words)
        self.k = np.array(degrees)
        check(self.words @ self.words.conj().T / self.d, np.eye(len(words)), "basis")

    def coeff(self, x):
        return self.words.conj() @ x.ravel() / self.d

    def matrix(self, v):
        return (v @ self.words).reshape(self.d, self.d)

    def weighted(self, x):
        return abs(self.coeff(x)) ** 2 @ (2.0**self.k)

    def degree(self, x):
        return abs(self.coeff(x)) ** 2 @ self.k

    def act(self, z, x):
        return self.matrix(self.coeff(x) * 2.0 ** (-z * self.k / 2))

    def derivative(self, x, skew):
        u = self.parity if skew else self.identity
        x = unit(x)
        check(x, u @ x.conj().T @ u, "real class")
        if not skew:
            check(self.coeff(x)[self.k == 1], 0, "no linear term")
        bound(fourth(x), self.weighted(x) ** 2, "real fourth moment")
        degree = self.degree(x)
        bound(deficit(x), 2 * degree, "real entropy derivative")

        vals, vectors = np.linalg.eigh(x.conj().T @ x)
        root = np.sqrt(np.maximum(0, vals)) + 1.0e-6
        root /= np.linalg.norm(root) / sqrt(self.d)

        def f(z):
            y = (vectors * root**z) @ vectors.conj().T
            left, right = self.act(np.conj(z), x), self.act(z, x)
            return inner(left, (right @ y + u @ y @ u @ right) / 2)

        check(f(0.0), 1, "interpolation anchor")
        for z in (0.07, 0.6 + 1.3j, 1 + 2.7j, -2.7j):
            bound(abs(f(z)), 1, "interpolation strip")
        h = 1.0e-4
        numerical = (f(-2 * h) - 8 * f(-h) + 8 * f(h) - f(2 * h)) / (12 * h)
        check(
            numerical,
            vals @ np.log(root) / self.d - log(2) * degree,
            "strip derivative",
        )

    def hanner(self, x):
        # Reflect exactly the direction of the linear coefficient.
        linear = self.coeff(x)[self.k == 1].real
        if np.linalg.norm(linear) > 1.0e-10:
            linear /= np.linalg.norm(linear)
            gamma = np.einsum("i,ijk->jk", linear, self.gamma)
        else:
            gamma = self.gamma[0]
        reflected = gamma @ self.parity @ x @ self.parity @ gamma
        a, b = (x + reflected) / 2, (x - reflected) / 2
        z = gamma @ b
        v = norm2(b)
        check(self.coeff(a)[self.k == 1], 0, "oriented Hermitian part")
        check(self.parity @ z.conj().T @ self.parity, z, "oriented second part")
        degree = self.degree(x)
        check(degree, self.degree(a) + self.degree(z) + v, "oriented degree split")
        parts = (1 - v) * deficit(unit(a)) + (
            v * deficit(unit(z)) if v > 1.0e-17 else 0.0
        )
        bound(deficit(x), parts + g(v), "Hanner derivative")
        spectra = [np.linalg.svd(m, compute_uv=False) for m in (a, b, x)]

        def gap(p):
            ra, rb, rx = [np.mean(s**p) for s in spectra]
            ap, bp = ra ** (1 / p), rb ** (1 / p)
            return ((ap + bp) ** p + abs(ap - bp) ** p) / 2 - rx

        check(gap(2.0), 0, "Hanner anchor")
        h = 1.0e-5
        check(
            (gap(2 + h) - gap(2 - h)) / (2 * h),
            log(2) / 2 * (parts + g(v) - deficit(x)),
            "Hanner gap slope",
        )
        bound(deficit(x), 2 * (degree - v) + g(v), "oriented entropy bound")
        for penalty in (2.0, 2.37, 3.0):
            t = optimum(penalty)
            bound(
                deficit(x) - penalty * degree, g(t) - penalty * t, "penalized entropy"
            )

    def sample(self, rng):
        # Balance the degrees in Q to exercise the small-degree estimates.
        raw = rng.normal(size=len(self.k))
        weights = rng.lognormal(0, 1.8, self.m + 1)
        for j, w in enumerate(weights):
            mask = self.k == j
            raw[mask] *= sqrt(w / (2**j * (raw[mask] @ raw[mask])))
        raw /= sqrt(weights.sum())
        even = self.k % 2 == 0
        a = raw[0] * self.identity
        v = self.matrix(raw * even) - a
        b = self.matrix(raw * ~even)
        c = self.matrix(raw * (~even & (self.k >= 3)))
        quad = self.matrix(raw * (self.k == 2))

        for k in range(1, self.m + 1):
            x = self.matrix(raw * (self.k == k))
            bound(
                norm2(quad @ x - x @ quad), 4 * k * norm2(quad) * norm2(x), "commutator"
            )
        alpha = 3 * sqrt(3) / 8
        bound(fourth(c), (alpha * self.weighted(c)) ** 2, "odd high degrees")
        bound(fourth(b), (0.75 * self.weighted(b)) ** 2, "all odd degrees")
        leak = sqrt(31) / 120 * sqrt(self.weighted(quad)) + alpha / 4 * sqrt(
            self.weighted(v - quad)
        )
        bound(abs(inner(v, c @ c)), leak * self.weighted(c), "quadratic interaction")
        self.derivative(a + v + c, False)
        self.derivative(a + v + 1j * b, True)

        # Start with a completely unrestricted complex matrix.
        x = unit(self.matrix(raw + 1j * rng.normal(size=len(raw)) / sqrt(len(raw))))
        left, s, right = np.linalg.svd(x, full_matrices=False)
        positives = ((left * s) @ left.conj().T, (right.conj().T * s) @ right)
        bound(
            sum(self.degree(y) for y in positives) / 2,
            self.degree(x),
            "positive replacement",
        )
        for y in positives:
            check(deficit(x), deficit(y), "singular values")
            self.hanner(y)

    def saturation(self, rng):
        # Dropping the real-subspace hypotheses fails already on one letter.
        trap = sqrt(0.9) * self.identity + sqrt(0.1) * self.gamma[0]
        less(self.weighted(trap) ** 2, fourth(trap))
        less(2 * self.degree(trap), deficit(trap))
        for v in (0.0, 1.0e-5, 0.02, optimum(2.0), 0.45, 0.5):
            direction = rng.normal(size=self.m)
            direction /= np.linalg.norm(direction)
            gamma = np.einsum("i,ijk->jk", direction, self.gamma)
            x = sqrt(1 - v) * self.identity + sqrt(v) * gamma
            self.hanner(x)
            check(deficit(x), g(v), "one-letter entropy")
            check(self.degree(x), v, "one-letter degree")


if __name__ == "__main__":
    scalar_bounds()
    bracket()
    print("Rational checks give 0.294406522187512 < v* < 0.294406522187514")
    print("and 0.149850166615755 < kappa < 0.149850166615756.")
    rng = np.random.default_rng(149850)
    for n in range(1, 5):
        test = Clifford(n)
        test.saturation(rng)
        for _ in range(16):
            test.sample(rng)
    print("Matrix checks passed for 2, 4, 6 and 8 generators.")
