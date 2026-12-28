"""Integer proof of the angular certificate for a quadratic grouping.

    python3 -BSO cap.py

The angular weights are part of the proof. To test them, this program
covers the two cosine half-intervals and the entire (p,d,r) cube. There
is no reliance on a sampled extremum or the optimizer that suggested
the coefficients. An undecided sign at the depth limit is an error.

Unless an explicit denominator is supplied, angular test values and
ratios are integers in units of 1/U and the grid endpoints use 1/R.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, lcm

# Cosine coefficients for the angular tests.  Units of 10^-6.
COEFF = (
    854288,
    -329908,
    -362098,
    407916,
    -294157,
    395668,
    386266,
    -643434,
    238344,
    283310,
    -504148,
    122382,
    28595,
    -10880,
    247495,
    -258722,
    48556,
    242015,
    -287369,
    -26785,
    107062,
    -89405,
    68392,
    -24027,
    -681,
    105011,
    -70701,
    -15766,
    47881,
    -40109,
)
N = len(COEFF)
J = N // 2
U = 10**12
C = 47650 * 10**6
R = 1 << 16


def need(ok, why):
    if not ok:
        raise ArithmeticError(why)


def ceildiv(x, y):
    return -((-x) // y)


def basis(fn):
    """Power coefficients of f_j=Re(w^j) with w=p+i sqrt((1-p^2)(1-d))."""
    last = {(0, 0): 1}
    now = {(1, 0): 1}
    for j, weight in enumerate(COEFF, 1):
        fn(j, weight, now)
        new = {}
        for poly, terms in [(now, [(1, 0, 2)]), (last, [(0, 0, -1), (0, 1, 1), (2, 1, -1)])]:
            for (p, d), v in poly.items():
                for m, n, t in terms:
                    pos = p + m, d + n
                    new[pos] = new.get(pos, 0) + v * t
        last, now = now, new


def bernstein(entries, deg):
    """Power coefficients to exact tensor Bernstein controls with a common denominator."""
    nr, nd = deg
    poly = {i: j for i, j in entries.items() if j != 0}
    den = 1
    for (p, d), v in poly.items():
        need(p <= nr and d <= nd, (p, d))
        den = lcm(den, comb(nr, p) * comb(nd, d) * v.denominator)
    mult = [(p, d, v * den // (comb(nr, p) * comb(nd, d))) for (p, d), v in poly.items()]
    return den, tuple(
        tuple(sum(v * comb(i, p) * comb(j, d) for p, d, v in mult) for i in range(nr + 1))
        for j in range(nd + 1)
    )


def halves(row):
    """de Casteljau at one half. The new denominator is multiplied by 2^degree."""
    n = len(row) - 1
    left = []
    right = []
    for j in range(n, -1, -1):
        left.append(row[0] << j)
        right.append(row[-1] << j)
        row = tuple(a + b for a, b in zip(row, row[1:]))
    return tuple(left), tuple(reversed(right))


def positive(t, depth=16):
    if min(t) >= 0:
        return 1
    need(depth > 0 and t[0] >= 0 and t[-1] >= 0, "density")
    return sum(positive(v, depth - 1) for v in halves(t))


def slices(table, p_axis):
    """Bisect a tensor of controls. Each row runs along the p axis."""
    if p_axis:
        return tuple(zip(*(halves(row) for row in table)))
    return tuple(tuple(zip(*t)) for t in slices(tuple(zip(*table)), True))


def initialize():
    """Check the two signs of cos(theta) and prepare G, H and D on the square."""
    g = {}
    h = {}
    poly = {(0, 0): 1000000}
    D = {(0, 0): 1, (1, 0): 1, (0, 1): F(-1, 2), (2, 1): F(1, 2)}

    def put(j, weight, now):
        f = h if j % 2 else g
        for k, v in now.items():
            if v == 0:
                continue
            f[k] = f.get(k, 0) + F(weight * v, j * 10**6)
            if k[1] == 0:
                poly[k] = poly.get(k, 0) - weight * v

    basis(put)
    for sign in (-1, 1):
        _, rows = bernstein({(p, d): v * sign**p for (p, d), v in poly.items()}, (N, 0))
        print("density intervals", sign, positive(rows[0]))
    data = [bernstein(f, (N, J)) for f in (g, h, D)]
    den = lcm(*(q for q, _ in data))
    return den, tuple(tuple(tuple(x * (den // q) for x in t) for t in a) for q, a in data)


@lru_cache(None)
def logup(j):
    """An upper bound for U*log(j/512) by the arctanh series."""
    need(128 <= j <= 1024, j)
    a = j - 512
    b = j + 512
    v = 0
    for k in range(1, 60, 2):
        v += ceildiv(2 * U * a**k, k * b**k)
    # The tail is bounded in absolute value by one unit.
    return v + 1


def tangent(s):
    j = max(128, min(1024, round(512 * s)))
    return j, logup(j) - U


def threshold(tables, den):
    """Smallest t in [-2,1] on the 1/U lattice passing the coefficient test.

    The two inequalities are H >= 0 and G + c + t H >= tangent(D).
    With h=0 there is only a sign test. No division by zero is needed.
    """
    g, h, D = tables
    mid = F(sum(t[i] for t in (D[0], D[-1]) for i in (0, -1)), 4 * den)
    j, a = tangent(mid)
    b = den * (a - C) * j
    T = -2 * U
    for gg, hh, dd in zip(g, h, D):
        for x, y, z in zip(gg, hh, dd):
            if y < 0:
                return None
            top = b + U * (512 * z - j * x)
            if top > j * y * U:
                return None
            if y:
                T = max(T, ceildiv(top, j * y))
    return T


def value0(p, r):
    # p,r in units 1/R. Return the upper numerator of the ratio in units 1/U.
    return max(
        ceildiv(U * (R - r), R),
        ceildiv(U * (R - p) * (R + r), R * (R + p)),
        ceildiv(U * (p + r) ** 2, 4 * R * (R + p)),
    )


def value1(p, r):
    """The d=1 ratio. Use the right endpoint until the vertex enters."""
    v = R * R + p * p
    if 2 * p * (2 * R + r) <= v:
        cost = ceildiv(U * (R - p) ** 2 * (R + r), R * (R + p) ** 2)
    else:
        cost = ceildiv(U * (v + 2 * p * r) ** 2, 8 * R * p * (R + p) ** 2)
    return max(cost, ceildiv(U * (R - r), R))


def ratio(box, r):
    """Bound the ratio on a whole rectangle at the given semicircle coordinate.

    First majorize m0 and m1. Take the more expensive endpoint of the range
    of z. The ceiling applies even to the signed difference g-f.
    """
    lo, hi, c, d = box
    f = max(value0(lo, r), value0(hi, r))
    g = value1(lo, r)
    p, t = (hi, d) if g >= f else (lo, c)
    return f + ceildiv((g - f) * t * (R + p), 2 * R * R - t * (R - p))


@lru_cache(None)
def branch(den, g, h):
    return (den << N), halves(g), halves(h)


def checkr(box, T, den, g, h, a=0, b=R, aa=None, bb=None):
    """Count verified r intervals. Return zero to request rectangle refinement.

    At index k the affine interpolation of the two endpoint majorants has
    coefficient ((N-k)*aa + k*bb)/(N*U). Clear the denominators in the test
    G + c - (T/U)*H >= tangent(interpolation).
    """
    if aa is None:
        aa = ratio(box, a)
    if bb is None:
        bb = ratio(box, b)
    j, l = tangent(F(aa + bb, 2 * U))
    const = (C - l) * j * N
    factor = N * j
    passed = True
    for k, (x, y) in enumerate(zip(g, h)):
        if factor * (x * U - y * T) + den * (const - 512 * ((N - k) * aa + k * bb)) < 0:
            passed = False
            break
    if passed:
        return 1
    # If an endpoint test fails, request a smaller rectangle immediately.
    for k, val in [(0, aa), (-1, bb)]:
        j, l = tangent(F(val, U))
        if j * (g[k] * U - h[k] * T + den * (C - l)) < 512 * val * den:
            return 0
    if b - a <= 1:
        return 0
    m = (a + b) // 2
    mm = ratio(box, m)
    nd, gg, hh = branch(den, g, h)
    p = checkr(box, T, nd, gg[0], hh[0], a, m, aa, mm)
    if not p:
        return 0
    q = checkr(box, T, nd, gg[1], hh[1], m, b, mm, bb)
    return p + q if q else 0


def verify():
    base, allpolys = initialize()
    args = base, allpolys[0][0], allpolys[1][0]
    total = leaves = intervals = 0
    maxp = maxd = 0

    def verify_box(tables, den, box):
        nonlocal total, leaves, intervals, maxp, maxd
        total += 1
        if total % 2000 == 0:
            print("Covered rectangles", leaves, "and intervals", intervals, flush=True)
        T = threshold(tables, den)
        i = checkr(box, T, *args) if T is not None else 0
        if i:
            leaves += 1
            intervals += i
            maxp = max(maxp, (R // (box[1] - box[0])).bit_length() - 1)
            maxd = max(maxd, (R // (box[3] - box[2])).bit_length() - 1)
            return
        a, b, c, d = box
        p_axis = ((b - a) * 5 >= d - c and b - a > 1) or d - c == 1
        need(max(b - a, d - c) > 1, (box, T))
        if p_axis:
            m = (a + b) // 2
            boxes = ((a, m, c, d), (m, b, c, d))
            newden = den << N
        else:
            m = (c + d) // 2
            boxes = ((a, b, c, m), (a, b, m, d))
            newden = den << J
        for terms, rect in zip(zip(*(slices(t, p_axis) for t in tables)), boxes, strict=True):
            verify_box(terms, newden, rect)

    verify_box(allpolys, base, (0, R, 0, R))
    need(2 * C < 2 * U // 21 + 2 * U // (3 * 21**3), "exponential comparison")
    need(2 * U * 3**61 * 25 < 61 * 16 * 5**61, "series tail")
    need((leaves, intervals) == (5182, 26542), "cover changed")
    print("Maximal depths in p and d", maxp, maxd)
    print(
        "Certified",
        leaves,
        "rectangles and",
        intervals,
        "intervals. The upper base is below 22/5.",
    )


if __name__ == "__main__":
    verify()
