"""Verification for two binary events including their complementary outcomes."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import pairwise
from math import gcd, lcm

from event import convert, floor_to, floors, integer_row, piece, split2d, test

rho = F(107, 500)


# The conditional two-dimensional state on the plane. The sign and
# half-angle parameter h cover the disk. Its perpendicular component
# is unnecessary in the upper bound on the mean Gram matrix.
def coords(r, h, sgn):
    m = 1 + 8 * h * h
    v = sgn * r * (1 - 8 * h * h) / m
    w = sgn * r * 2 * h / m
    u = (-v + 8 * w) / 3
    wp = (v + w) / 3
    p = (1 + v) / 2
    t = (1 + u) / 2
    delta = 2 * (F(1, 3) + 4 * r * r / 45)
    e, f = delta * w * w, delta * wp * wp
    c = (p + t) / 2 - F(1, 3) + delta * w * wp
    return m**5, p, t, c, e, f


# Five angular fields, then four triples of power coefficients in s
# for each ordering. Every field is scaled by the same positive m.
def values(r, h, sgn):
    m, p, t, c, e, f = coords(r, h, sgn)

    def fields(p, t, e, f):
        q = 1 - p

        def row(s):
            w = 1 - s * p
            U = p * w
            g1 = q * U * f
            g2 = g1 + (1 - s) * p * ((t - c) ** 2 - e * f)
            g3 = q * (U * f + (c - s * p * t) ** 2 - e * f)
            g4 = g3 + g2 - g1 - (1 - s) * e * w * t * t
            return g1, g2, g3, g4

        a, b, d = row(0), row(1), row(-1)
        return tuple(
            z
            for q0, q1, q2 in zip(a, b, d)
            for z in (q0, (q1 - q2) / 2, (q1 + q2) / 2 - q0)
        )

    return tuple(
        m * z for z in (p, t, 1, c, p * t) + fields(p, t, e, f) + fields(t, p, f, e)
    )


# Divide out common positive factors after interpolation or a split.
def short(a):
    g = 0
    for row in a:
        for q in row:
            g = gcd(g, gcd(*q))
            if g == 1:
                return tuple(map(tuple, a))
    return tuple(tuple(tuple(x // g for x in q) for q in row) for row in a)


@lru_cache(None)
def box(sgn, h0, h1):
    vals = [
        [values(F(i, 7), h0 + (h1 - h0) * F(j, 10), sgn) for j in range(11)]
        for i in range(8)
    ]
    d = lcm(*(x.denominator for row in vals for p in row for x in p))
    v = [convert([tuple(int(d * x) for x in p) for p in row]) for row in vals]
    return short(tuple(zip(*(convert(row) for row in zip(*v)))))


@lru_cache(None)
def grid(d):
    # decimals to cover x < 63/100
    xx = [F(i, 100 * d) for i in range(36 * d)] + [F(i, 100) for i in range(36, 64)]
    return [(a, b) for a, b in pairwise(xx)]


@lru_cache(None)
def gain(x, S):
    return max(F(0), (x - S) / (1 - S)) if S < 1 else F(0)


@lru_cache(None)
def base(x, S):
    w = 1 - x * x
    dx = min(x * x, S * (1 + x) ** 2 / 4)
    return 1 / ((1 + 3 * dx / 4) * (1 + dx / w) * (1 + F(21, 16) * dx / w))


@lru_cache(None)
def localB(x, P, S):
    return floor_to((1 - S) * base(x, P) + S * base(x, F(1)))


@lru_cache(None)
def localD(x, T):
    return min(F(1, 6), floors(gain(x, T), gain(x, T))[2])


@lru_cache(None)
def limits(x, y, P):
    mu, la, *_ = floors(x, y)
    mu = max(mu, F(1, 3))
    g = 1 + P * (3 * mu - 1)
    return floor_to(mu / g), floor_to(la * (1 - P) / (g * (g + P * la / 2)))


@lru_cache(None)
def cbase(x, y, b0, b1):
    return piece(x, y, b0, b1)[4]


@lru_cache(None)
def static(A, B):
    return integer_row((1, B, -A, -A * B))


@lru_cache(None)
def first(x, y, S, P):
    mu, la = limits(x, y, P)
    h = localB(y, P, S)
    M, L, N = integer_row((mu * h, la, F(1)))
    test(h > 0 and mu >= F(1, 4) and la >= 0, "scalar coefficients")
    ymax = h / 6
    turn = F(107 * M, 500 * N - 107 * L) if 107 * L < 500 * N else ymax
    q = min(turn, ymax)
    return (M, L, N, q.numerator, q.denominator, static(rho, ymax))


# Test a+ey+fy^2 over [lo/d,hi/d], or over [0,b/q] when d=0.
def all_quad(data, pars, lo=0, hi=0, d=0):
    M, L, N, b, q, _ = pars
    for x, y, z, w in data:
        a = M * x
        e = L * x + M * y - N * z
        f = L * y - N * w
        if d:
            if (a * d + e * lo) * d + f * lo * lo < 0 or (
                a * d + e * hi
            ) * d + f * hi * hi < 0:
                return False
            if e * d + 2 * f * lo < 0 < e * d + 2 * f * hi and 4 * a * f < e * e:
                return False
        else:
            if a < 0 or (a * q + e * b) * q + f * b * b < 0:
                return False
            if e < 0 < e * q + 2 * f * b and 4 * a * f < e * e:
                return False
    return True


# The check at the upper saturation endpoint has already succeeded.
# On each of sixteen subintervals try the affine test at its lower
# endpoint, the quadratic, then the exchanged test with a smaller cost.
def pieces(D, E, x, y, S, P, T, pars):
    if x >= F(3, 10):
        return False
    h = localB(y, P, S)
    D0 = localD(x, T)
    intervals = 16
    l = F(0)
    for i in range(intervals):
        r = F(i + 1, intervals * 6)
        lo, hi = l * h, r * h
        N = lcm(lo.denominator, hi.denominator)
        if not check(D, static(rho, lo)) and not all_quad(
            D, pars, int(lo * N), int(hi * N), N
        ):
            c = cbase(x, y, l, r)
            if not check(E, static(c + (rho - c) * T, D0)):
                return False
        l = r
    return True


@lru_cache(None)
def slot(a, b):
    return [integer_row((1, (v + w) / 2, v * w)) for v, w in [(a, a), (a, b), (b, b)]]


def data(qs, off, l, r):
    result = []
    for x, y, z in slot(l, r):
        for q in qs:
            i = off
            result.append(
                (
                    x * q[i] + y * q[i + 1] + z * q[i + 2],
                    x * q[i + 3] + y * q[i + 4] + z * q[i + 5],
                    x * q[i + 6] + y * q[i + 7] + z * q[i + 8],
                    x * q[i + 9] + y * q[i + 10] + z * q[i + 11],
                )
            )
    return result


# Moving a failed row to the front speeds subsequent checks and
# leaves the set of rows unchanged.
def check(v, q):
    a, b, c, d = q
    for k, (x, y, z, w) in enumerate(v):
        if a * x + b * y + c * z + d * w < 0:
            v[0], v[k] = v[k], v[0]
            return False
    return True


def limit(qs, k):
    return next(
        t
        for t in [
            F(1, 2),
            F(11, 20),
            F(3, 5),
            F(13, 20),
            F(7, 10),
            F(3, 4),
            F(4, 5),
            F(17, 20),
            F(9, 10),
            F(19, 20),
            F(1),
        ]
        if all(z[k] * t.denominator <= t.numerator * z[2] for z in qs)
    )


only = static(rho, F(0))


def unrefined(qs, i, l, r):
    # replace Cs^2 by Cl Cs in the unrefined determinant on Cs>0.
    for a, b in [(l, l), (l, r)]:
        v = integer_row((2, a + b, 2 * a * b, 2, 2 * b))
        for q in qs:
            x = q[i] * v[3] + q[i + 1] * v[4]
            # g3=(1-p)[(1-sp)p f + (c-spt)^2-ef]
            y = (
                x
                + (q[i + 6] - q[i]) * v[0]
                + (q[i + 7] - q[i + 1]) * v[1]
                + q[i + 8] * v[2]
            )
            if 500 * x < 107 * y:
                return False
    return True


def filter_rows(D):
    kept = []
    for x, y, z, w in D:
        # nonnegative for all A in [0,1], B in [0,1/6]
        if x >= 0 and x * 6 + y >= 0 and x >= z and (6 * x + y) >= 6 * z + w:
            continue
        kept.append((x, y, z, w))
    return kept


@lru_cache(600)
def subdivide(parent, depth):
    return tuple(short(pa) for pa in split2d(parent, depth % 2))


@lru_cache(None)
def quota(x, T):
    return static(rho, localD(x, T))


# Entries of D and E correspond to the first and exchanged tests.
# Failures at a parent must be checked again on both half rectangles.
def testbox(patch, l, r, tasks, depth=0, tag=""):
    rows = [v for row in patch for v in row]
    if all(p[3] * l.denominator <= p[4] * l.numerator for p in rows):
        return 1
    if unrefined(rows, 5, l, r) or unrefined(rows, 17, l, r):
        return 1
    D = filter_rows(data(rows, 5, l, r))
    if check(D, only):
        return 1
    E = filter_rows(data(rows, 17, l, r))
    if check(E, only):
        return 1
    if depth < 2:
        return sum(
            testbox(P, l, r, tasks, depth + 1, tag + str(k))
            for k, P in enumerate(subdivide(patch, depth))
        )
    P = r * limit(rows, 0)
    T = r * limit(rows, 1)
    good = all(p[1] >= p[3] for p in rows)
    bad = []
    for x, y in tasks:
        q = quota(x, T)
        if check(E, q):
            continue
        if not good or x >= F(63, 100):
            bad.append((x, y))
            continue
        pars = first(x, y, r, P)
        if not check(D, pars[-1]):
            bad.append((x, y))
            continue
        if all_quad(D, pars) or pieces(D, E, x, y, r, P, T, pars):
            continue
        bad.append((x, y))
    if not bad:
        return 1
    if depth >= 21:
        raise ValueError("unresolved", tag, l, r, bad[:7], P, T, good)
    return sum(
        testbox(Pa, l, r, bad, depth + 1, tag + str(k))
        for k, Pa in enumerate(subdivide(patch, depth))
    )


def testgroup(l, r):
    steps = 0
    tasks = grid(2) + [(F(63, 100), F(1))]
    cut = [-F(1, 2), -F(1, 4), F(0), F(1, 2)]
    for e in [1, -1]:
        for h, j in pairwise(cut):
            v = testbox(box(e, h, j), l, r, tasks, tag=str((e, h, j)) + " ")
            steps += v
    return steps


# Endpoints of the plane weight intervals in thousandths.
CUTS = (
    0,
    2,
    5,
    8,
    12,
    16,
    20,
    25,
    30,
    36,
    42,
    48,
    55,
    62,
    70,
    79,
    89,
    100,
    115,
    135,
    155,
    180,
    210,
    240,
    280,
    330,
    385,
    460,
    550,
    650,
    700,
    1000,
)


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--part",
        choices=(0, 1, 2),
        type=int,
        help="run just one of three consecutive sets of intervals",
    )
    args = parser.parse_args()
    l = F(3, 5)
    h = sum(l**i / (2 * i + 1) for i in range(21))
    test(((1 - l) ** (-1) - h) / (2 * h * h) - 1 + 1 / h < l * l / 4, "derivative")
    test(
        CUTS[0] == 0 and CUTS[-1] == 1000 and all(a < b for a, b in pairwise(CUTS)),
        "coverage",
    )
    count = 0
    nt = 0
    for i, (a, b) in enumerate(pairwise(CUTS)):
        if args.part is not None and args.part != (0 if i < 7 else 1 if i < 17 else 2):
            continue
        n = testgroup(F(a, 1000), F(b, 1000))
        nt += 1
        count += n
        print(
            "Plane weights",
            a,
            b,
            "in thousandths,",
            n,
            "terminal rectangles",
            flush=True,
        )
    test(nt == (31 if args.part is None else (7, 10, 14)[args.part]), "interval count")
    print("Verified", nt, "intervals and", count, "terminal rectangles")


if __name__ == "__main__":
    main()
