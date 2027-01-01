"""Exact certificates for Common lifts of Pauli observables and optimal fidelity on three qubits.

Run with python3 -I -B check.py. The proof needs only the standard library.
All comparisons use integers, fractions or outward rational intervals.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod

# Rounding to this grid avoids large intermediate fraction denominators.
# Every operation encloses the exact result, including at negative inputs.
SCALE = 10**40


@dataclass(frozen=True, init=False)
class Interval:
    lo: Q
    hi: Q

    def __init__(self, lower, upper=None):
        if isinstance(lower, Interval):
            assert upper is None
            lo, hi = lower.lo, lower.hi
        else:
            assert not isinstance(lower, float) and not isinstance(upper, float)
            lo = Q(lower)
            hi = lo if upper is None else Q(upper)
        assert lo <= hi
        object.__setattr__(self, "lo", Q((lo * SCALE).__floor__(), SCALE))
        object.__setattr__(self, "hi", Q((hi * SCALE).__ceil__(), SCALE))

    def __add__(self, other):
        y = Interval(other)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-Interval(other))

    def __rsub__(self, other):
        return Interval(other) - self

    def __mul__(self, other):
        y = Interval(other)
        values = [a * b for a, b in product((self.lo, self.hi), (y.lo, y.hi))]
        return Interval(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = Interval(other)
        assert y.lo > 0
        return self * Interval(1 / y.hi, 1 / y.lo)

    def __rtruediv__(self, other):
        return Interval(other) / self

    def __pow__(self, exponent):
        assert isinstance(exponent, int) and exponent > 0
        value = self
        for _ in range(exponent - 1):
            value *= self
        return value

    def sqrt(self):
        assert self.lo > 0
        a = isqrt((self.lo * SCALE**2).__floor__())
        b = isqrt((self.hi * SCALE**2).__floor__())
        return Interval(Q(a, SCALE), Q(b + 1, SCALE))

    def abs_upper(self):
        return max(abs(self.lo), abs(self.hi))

    def inside(self, lo, hi):
        assert Q(lo) < self.lo <= self.hi < Q(hi), (lo, self, hi)


CUBIC = Interval("0.675130870566645", "0.675130870566647")
T = Interval("0.67480710197962", "0.67480710197964")
J = Interval("1.58030942", "1.58030943")


def probabilities(t):
    return [(1 + 3 * t) / 4] + [(1 - t) / 4] * 3


def check_thresholds():
    def cubic(x):
        return x**3 + 3 * x**2 - x - 1

    assert cubic(CUBIC.lo) < 0 < cubic(CUBIC.hi)
    assert Q(2, 3) < T.lo < T.hi < CUBIC.lo < CUBIC.hi < Q(10127, 15000)
    assert cubic(Q(10127, 15000)) == Q(36723383, 3375000000000)
    (3 * (1 - CUBIC) / 4).inside("0.243651847075", "0.243651847076")
    (3 * (1 - T) / 4).inside("0.243894673515", "0.243894673516")


# Each entry is per word, with the three counts ordered as in Table 1.
MASS = {
    (2, 0, 0): 9481,
    (1, 1, 0): 17555,
    (1, 0, 1): 5192,
    (0, 0, 2): 1098,
    (3, 0, 0): 2573,
    (2, 1, 0): 5659,
    (2, 0, 1): 1781,
    (1, 1, 1): 2138,
    (1, 0, 2): 574,
    (0, 0, 3): 12,
}


def mass(g, error):
    zeros = error.count(0)
    matches = sum(i == j for i, j in zip(g, error))
    key = max(zeros, matches), min(zeros, matches), len(g) - zeros - matches
    return Q(MASS[key], 10**5)


def gram(g, h):
    # Both words here have weight at least two. Positions outside their
    # support contribute the original local probability to the weight.
    p = probabilities(CUBIC)

    def weight(word, error):
        idle = prod(p[e] for i, e in zip(word, error) if i == 0)
        active, labels = zip(*((i, e) for i, e in zip(word, error) if i))
        return idle * CUBIC ** len(active) * mass(active, labels)

    return sum(
        weight(g, e) * weight(h, e) / prod(p[k] for k in e)
        for e in product(range(4), repeat=3)
    )


def check_three():
    for n in (2, 3):
        for g in product((1, 2, 3), repeat=n):
            total = Q(0)
            for error in product(range(4), repeat=n):
                shifted = tuple(i ^ j for i, j in zip(g, error))
                assert mass(g, error) == mass(g, shifted)
                total += mass(g, error)
            assert total == 1

    # Classify every ordered commuting pair, independently of the formulas.
    words = [w for w in product(range(4), repeat=3) if w.count(0) <= 1]
    counts = Counter()
    for g, h in product(words, repeat=2):
        a, b = sorted((sum(map(bool, g)), sum(map(bool, h))))
        m = sum(bool(i and j and i != j) for i, j in zip(g, h))
        if m % 2 == 0:
            shared = sum(bool(i and j) for i, j in zip(g, h))
            counts[a, b, shared, m] += 1
    assert counts == {
        (2, 2, 2, 0): 27,
        (2, 2, 2, 2): 108,
        (2, 2, 1, 0): 162,
        (2, 3, 2, 0): 162,
        (2, 3, 2, 2): 648,
        (3, 3, 3, 0): 27,
        (3, 3, 3, 2): 324,
    }
    reps = [
        (110, 110),
        (110, 220),
        (110, 101),
        (110, 111),
        (110, 221),
        (111, 111),
        (111, 221),
    ]
    a, b, c, d, e, f, j = (
        gram(tuple(map(int, str(g))), tuple(map(int, str(h)))) for g, h in reps
    )
    t = CUBIC
    A2 = a.hi + 4 * (b - t**2).abs_upper() + 2 * (c - t**2).abs_upper()
    A3 = f.hi + 12 * (j - t**2).abs_upper()
    cross = Q(7, 4) * (d - t).abs_upper() + 12 * (e - t**3).abs_upper()
    assert Q(7, 4) ** 2 > 3
    assert A2 < Q("0.92974") and A3 < Q("0.84235") and cross < Q("0.08968")
    assert (1 - A2) * (1 - A3) > cross**2
    print(
        "Three sites:", sum(counts.values()), "ordered commuting pairs in seven classes"
    )
    print("  A2 < 0.92974, A3 < 0.84235, C < 0.08968")


def pair_terms(A, B, x, z, r):
    """Coefficients of (1, theta) in (lambda + theta*d)/t^4."""
    y = r - x - 2 * z
    h = (Q(1, 2) - r) / 2 - z
    lam = (
        x * x / A**2
        + (2 * y * y + 4 * z * z) / (A * B)
        + (x * x + 4 * z * z + 4 * h * h) / B**2
    )
    mixed = (
        x * x / A**2
        + (4 * y * z + 2 * z * z) / (A * B)
        + (2 * x * h + h * h + 2 * z * z + 4 * z * h) / B**2
    )
    return lam, mixed


def check_sparse():
    x, y, z, h = (Q(v, 10000) for v in (10, 2762, 334, 446))
    assert 2 * x + 2 * y + 8 * z + 4 * h == 1
    r = x + y + 2 * z
    t = CUBIC
    A, B = probabilities(t)[:2]
    lam, d = pair_terms(A, B, x, z, r)
    c = t**4 * (r * r * (1 / A + 1 / B) + 2 * (Q(1, 2) - r) ** 2 / B)
    bound = (
        (t**4 * lam).hi
        + 4 * (t**4 * d - t**2).abs_upper()
        + 19 * (c - t**2).abs_upper()
    )
    assert bound < Q("0.99684")
    print("Sparse supports: coefficient < 0.99684")


def check_projections():
    """Exercise the projection formula on signed, nonlocal real weights."""
    t = Q(27, 40)
    p = probabilities(t)
    n = 4
    pairs = list(combinations(range(n), 2))
    errors = list(product(range(4), repeat=n))
    law = {e: prod(p[i] for i in e) for e in errors}
    # Error order I,Z,X,Y.  Unused labels have a symmetric density with
    # mean one, deliberately different from the constant density.
    inactive = [Q(1, 2) / p[0]] + [Q(1, 6) / p[1]] * 3
    b = (0, 1, Q(-1, 2), Q(-1, 2))
    r, s = Q(33, 100), Q(17, 50)
    x, z = Q(-1, 100), Q(3, 100)
    y, h = r - x - 2 * z, (Q(1, 2) - r) / 2 - z
    single = (s, s, Q(1, 2) - s, Q(1, 2) - s)
    W = ((x, y, z, z), (y, x, z, z), (z, z, h, h), (z, z, h, h))
    assert sum(single) == 1 and sum(map(sum, W)) == 1

    def density(e, sites):
        labels = [e[i] for i in sites]
        mass = single[labels[0]] if len(sites) == 1 else W[labels[0]][labels[1]]
        extra = prod(inactive[e[i]] for i in range(n) if i not in sites)
        return t ** len(sites) * mass * extra / prod(p[i] for i in labels)

    projected = {}
    for e in errors:
        shifted = (e[0] ^ 1, e[1] ^ 1, e[2], e[3])
        assert law[e] * density(e, (0, 1)) == law[shifted] * density(shifted, (0, 1))
        one = [density(e, (i,)) for i in range(n)]
        projected[e] = sum(
            density(e, (i, j)) - t * (one[i] + one[j]) + t * t for i, j in pairs
        )
    # The ratio w/p itself does not have the symmetry of the weights.
    assert density((0, 0, 0, 0), (0, 1)) != density((1, 1, 0, 0), (0, 1))
    for i in range(n):
        inner = sum(law[e] * projected[e] * b[e[i]] for e in errors)
        assert inner == 2 * (n - 1) * t**2 * (r - s)
    for i, j in pairs:
        inner = sum(law[e] * projected[e] * b[e[i]] * b[e[j]] for e in errors)
        assert inner == t**2 * (x - 2 * z + h)
    print("Projection formula: ten coefficients on all 256 four-site errors")


def stationary(t, theta):
    """Evaluate the inner minimum in the degree-two crossing equation."""
    A, B = probabilities(t)[:2]
    mu = 1 - t * t / (A + B)
    alpha = 1 / A + 3 / B
    center = 2 * A * B / ((A + B) * mu)
    radius = ((1 / t**2 - 1 / mu) / alpha).sqrt()
    R = center + radius

    def value(x, z, r=R):
        lam, d = pair_terms(A, B, x, z, r)
        return t**4 * (lam + theta * d) - theta * t * t

    # Recover the exact coefficients of this quadratic by interpolation.
    f00 = value(0, 0)
    f10, fm10 = value(1, 0), value(-1, 0)
    f01, f0m1 = value(0, 1), value(0, -1)
    hxx = f10 + fm10 - 2 * f00
    hzz = f01 + f0m1 - 2 * f00
    hxz = value(1, 1) - f10 - f01 + f00
    gx = (f10 - fm10) / 2
    gz = (f01 - f0m1) / 2
    det = hxx * hzz - hxz * hxz
    assert hxx.lo > 0 and det.lo > 0
    x = (hxz * gz - hzz * gx) / det
    z = (hxz * gx - hxx * gz) / det
    y, h = R - x - 2 * z, (Q(1, 2) - R) / 2 - z
    lam, d = pair_terms(A, B, x, z, R)
    dr = (value(x, z, R + 1) - value(x, z, R - 1)) / 2

    # Differentiate at fixed x,z. The envelope formula removes their
    # derivatives but requires the full derivative of the radius R(t).
    Ap, Bp = Q(3, 4), Q(-1, 4)
    mup = -2 * t / (A + B) + t * t * (Ap + Bp) / (A + B) ** 2
    alphap = -Ap / A**2 - 3 * Bp / B**2
    centerp = center * (Ap / A + Bp / B - (Ap + Bp) / (A + B) - mup / mu)
    radiusp = (-2 / t**3 + mup / mu**2 - alphap * radius**2) / (2 * radius * alpha)
    term0 = (1 + theta) * x * x / A**2
    term1 = (2 * y * y + 4 * z * z + theta * (4 * y * z + 2 * z * z)) / (A * B)
    term2 = (
        x * x
        + 4 * z * z
        + 4 * h * h
        + theta * (2 * x * h + h * h + 2 * z * z + 4 * z * h)
    ) / B**2
    dt = (
        4 * t**3 * (lam + theta * d)
        - 2 * theta * t
        + dr * (centerp + radiusp)
        - t**4 * (term0 * 2 * Ap / A + term1 * (Ap / A + Bp / B) + term2 * 2 * Bp / B)
    )
    return {
        "r": R,
        "x": x,
        "z": z,
        "value": value(x, z),
        "dr": dr,
        "dt": dt,
        "dtheta": t**4 * d - t * t,
    }


def check_crossing():
    info = stationary(T, J)
    info["r"].inside("0.3321685", "0.3321695")
    info["x"].inside("-0.0101675", "-0.0101665")
    info["z"].inside("0.0325655", "0.0325665")
    info["dr"].inside("-7.29", "-7.27")
    info["dt"].inside(131, 133)
    assert info["dtheta"].abs_upper() < Q("5e-8")
    stationary(T, Interval(J.lo))["dtheta"].inside("2e-9", "3e-9")
    stationary(T, Interval(J.hi))["dtheta"].inside("-3e-9", "-2e-9")
    mid = Interval((J.lo + J.hi) / 2)
    low = stationary(Interval(T.lo), mid)["value"] - 1
    high = stationary(Interval(T.hi), mid)["value"] - 1
    # Mean value theorem at the lower endpoint, midpoint test at the upper.
    (low + info["dtheta"] * (J - mid)).inside("-1.3e-12", "-1.2e-12")
    high.inside("1.3e-12", "1.4e-12")
    print("Uniform degree two: 0.67480710197962 < t_pair < 0.67480710197964")


def check_obstruction():
    """Lower-bound the quadratic form in (x,z,r,1) at length 175."""

    def add(*vectors):
        return tuple(map(sum, zip(*vectors)))

    def scale(factor, v):
        return tuple(factor * vj for vj in v)

    matrix = [[Q(0)] * 4 for _ in range(4)]

    def square(coeff, v):
        assert coeff >= 0
        for i, j in product(range(4), repeat=2):
            matrix[i][j] += coeff * v[i] * v[j]

    N, theta = 174, Q(79, 50)
    X, Z, R, one = [tuple(Q(i == j) for i in range(4)) for j in range(4)]
    Y = add(R, scale(-1, X), scale(-2, Z))
    H = add(scale(Q(1, 4), one), scale(Q(-1, 2), R), scale(-1, Z))
    p = probabilities(CUBIC)
    A, B = p[:2]
    t_min, t_max = CUBIC.lo, CUBIC.hi

    def weight(a, b, i):
        if a in (0, i) and b in (0, i):
            return X if a == b else Y
        if a in (0, i) or b in (0, i):
            return Z
        return H

    for a, b in product(range(4), repeat=2):
        c = t_min**4 / (p[a].hi * p[b].hi)
        vs = [weight(a, b, i) for i in (1, 2, 3)]
        square(c * (1 - theta / 2), vs[0])
        square(c * theta / 6, add(*vs))
    matrix[3][3] -= 1 + theta * t_max**2 + 48 * (1 - t_min * t_min) ** 2 / (2 * N)

    # Lower bounds on the nonnegative terms of the projection inequality.
    s0, eps, error = Q("0.321814434404"), Q("1e-6"), Q("1e-11")
    s = 2 * A * B / ((A + B) * CUBIC**2)
    assert (s - s0).abs_upper() < error
    square(48 * 8 * t_min**4 / (3 * B.hi) * (1 - eps), add(R, scale(-s0, one)))
    matrix[3][3] -= 48 * 8 * t_max**4 / (3 * B.lo) * error**2 / eps
    square(48 * 4 * t_min**4 / (9 * B.hi**2 * 2 * N), add(X, scale(-2, Z), H))

    for k, minimum in enumerate((41, 160, 352, Q("1e-4"))):
        assert matrix[k][k] > minimum
        for i, j in product(range(k + 1, 4), repeat=2):
            matrix[i][j] -= matrix[i][k] * matrix[k][j] / matrix[k][k]
    print("Length 175: elimination pivots exceed 41, 160, 352, 0.0001")


def pauli_data(p):
    """Real weights for the Pauli examples, omitting missing links."""
    assert all(x >= 0 for x in p) and sum(p) == 1
    t, mu, rows = [], [], []
    for i in (1, 2, 3):
        j, k = (h for h in (1, 2, 3) if h != i)
        t.append(p[0] + p[i] - p[j] - p[k])
        mu.append(4 * (p[0] * p[i] / (p[0] + p[i]) + p[j] * p[k] / (p[j] + p[k])))
        row = [
            2 * t[-1] / mu[-1] * p[e ^ i] / (p[e] + p[e ^ i]) if p[e] else Q(0)
            for e in range(4)
        ]
        assert all(p[e] * row[e] == p[e ^ i] * row[e ^ i] for e in range(4))
        assert sum(p[e] * row[e] for e in range(4)) == t[i - 1]
        rows.append(row)
    gram = [[sum(p[e] * x[e] * y[e] for e in range(4)) for x in rows] for y in rows]
    assert [row[i] for i, row in enumerate(gram)] == [v * v / m for v, m in zip(t, mu)]
    return t, gram


def check_signs():
    p = [Q(n, 100) for n in (75, 11, 7, 7)]
    # Verify sqrt(p0) > sqrt(p1)+2 sqrt(p2), by squaring twice.
    assert p[2] == p[3] and p[0] - p[1] - 4 * p[2] > 0
    assert 16 * p[1] * p[2] < (p[0] - p[1] - 4 * p[2]) ** 2
    t, C = pauli_data(p)
    assert t == [Q("0.72"), Q("0.64"), Q("0.64")]
    assert all(C[i][i] < 1 for i in range(3))
    signs = list(product((-1, 1), repeat=3))

    def base(s):
        return (
            1
            + sum(s[i] * t[i] for i in range(3))
            + sum(s[i] * s[j] * C[i][j] for i in range(3) for j in range(i))
        )

    lower = max(-base(s) for s in signs if prod(s) == 1)
    upper = min(base(s) for s in signs if prod(s) == -1)
    assert (lower, upper) == (Q(34440487, 55469575), Q(45435701, 55469575))
    for m in (lower, upper):
        w = {s: (base(s) + prod(s) * m) / 8 for s in signs}
        assert min(w.values()) >= 0 and sum(w.values()) == 1
        for i in range(3):
            assert sum(v * s[i] for s, v in w.items()) == t[i]
            for j in range(i):
                assert sum(v * s[i] * s[j] for s, v in w.items()) == C[i][j]

    a, b = Q(7, 10), Q(3, 20)
    t, C = pauli_data([a, b, b, Q(0)])
    assert [row[i] for i, row in enumerate(C)] == [Q(119, 120), Q(119, 120), Q(8, 15)]
    assert C[0][1] == a / 4
    # The leading minor of the sign test is impossible.
    assert t[0] + t[1] - 1 - C[0][1] > 1 - C[0][0]
    trine = (C[0][0] + C[1][1] - 2 * C[0][1]) / 4
    assert trine == a * a / (8 * b) and trine - (1 - a) == Q(13, 120)
    # Tailored measurement on the trine. The other two-by-two block is positive.
    assert Q(2, 9) - a / (36 * b) == Q(5, 54)
    assert 2 * b * Q(4, 3) == t[2]
    assert 1 - a - (a - 4 * b) ** 2 / (8 * b) == Q(7, 24)
    print("Pauli channels: eight sign probabilities, common trine excess 13/120, tailored slack 7/24")


def check_fidelity():
    """Scalar inequalities used for stability and for the single-axis bound."""
    t = CUBIC
    target = Q(10127, 15000)
    radius = Q("3e-6")
    assert (target - t).abs_upper() < radius
    assert (1 + 3 * target) / 4 == Q(15127, 20000)
    p = (1 - t) / 2
    # g(p) = (1+3t)/4 follows from (1+t)^2 (1-t) = 2 t^2.
    assert (1 / (2 * p.sqrt()) - Q(1, 2) - 3 * p.sqrt() / 2).lo > Q(1, 8)
    nu = 2 * t / (1 + t)
    assert (12 * nu + 2 * (4 * t - 2 * nu - nu**2)).hi < Q("0.45") * 25
    assert (t.lo - 36 * Q("1e-5")) ** 2 > Q("0.45")
    assert (1 - t.hi) ** 3 > Q("0.01")
    assert Q("0.06") * Q("0.14") > Q("0.09") ** 2
    assert Q("0.975") / (1 + Interval("0.2").sqrt().hi) > Q(2, 3)
    assert 8 * 150 * 25 * Q("1e-5") == Q("0.30")
    assert (t.hi + radius) * (2 * t.hi + radius) < 1
    assert 3 * 36 + 4800 * 25 < 121000
    assert 121000 * radius < 4 * (t.lo - radius) / t.hi
    assert 3 * radius < Q("1e-5")
    r = (Interval(13).sqrt() - 1) / 6
    ((1 - r**2) * (Q(1, 2) + r)).inside("0.7580756164", "0.7580756165")
    print("Three-site fidelity: stability constants and target 15127/20000")


def main():
    if not __debug__:
        raise SystemExit(
            "Run without Python optimization so all assertions are checked."
        )
    check_thresholds()
    check_three()
    check_fidelity()
    check_crossing()
    check_projections()
    check_sparse()
    check_obstruction()
    check_signs()
    print("All rational certificates passed.")


if __name__ == "__main__":
    main()
