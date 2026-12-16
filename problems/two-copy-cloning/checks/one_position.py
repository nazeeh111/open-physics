#!/usr/bin/env python3
"""Exact checks when a single player uses a fixed position.

Only rational interval arithmetic is used. Algebraic equalities on the
prescribed null directions follow from the stationary point proof in the paper.
All divisions round outwards at 60 decimal places.
Run with ordinary Python, without -O.
"""

from functools import lru_cache
from itertools import permutations, product
from math import isqrt

if not __debug__:
    raise SystemExit("Verification requires enabled assertions.")

SCALE = 10**60


def up(a, b):
    return -((-a) // b)


class I:
    """Closed intervals with integer endpoints in fixed units."""

    def __init__(self, lo, hi):
        assert isinstance(lo, int) and isinstance(hi, int) and lo <= hi
        self.lo, self.hi = lo, hi

    @staticmethod
    def of(a):
        if isinstance(a, I):
            return a
        assert isinstance(a, int)
        return I(SCALE * a, SCALE * a)

    def __add__(self, b):
        b = I.of(b)
        return I(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        b = I.of(b)
        p = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return I(min(p) // SCALE, up(max(p), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = I.of(b)
        assert b.lo > 0
        p = [(x * SCALE, y) for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return I(min(x // y for x, y in p), max(up(x, y) for x, y in p))

    def __rtruediv__(self, b):
        return I.of(b) / self

    def __pow__(self, n):
        assert isinstance(n, int) and n > 0
        a = self
        for _ in range(n - 1):
            a = a * self
        return a

    def root(self):
        assert self.lo >= 0
        return I(isqrt(self.lo * SCALE), isqrt(self.hi * SCALE) + 1)

    def inside(self, a, b, d):
        assert a * SCALE < d * self.lo <= d * self.hi < b * SCALE

    def sign(self):
        assert self.lo > 0 or self.hi < 0
        return 1 if self.lo > 0 else -1


def bracket(a, f):
    """Test a sign change at consecutive decimals."""
    p, q = a.split(".")
    unit = SCALE // (10 ** len(q))
    assert unit * 10 ** len(q) == SCALE
    n = int(p + q) * unit
    assert f(I(n, n)).sign() == -f(I(n + unit, n + unit)).sign()
    return I(n, n + unit)


def contact():
    # Fixed s. Solve n - mu d = n' - mu d' = 0.
    s = bracket(
        "5.19704249929008748623429523727620672162016298438694",
        lambda v: v**3 - 2 * v**2 - 17 * v + 2,
    )
    t = 2 / s
    p = (2 - t - t * t) / 2

    def data(c):
        g = (5 + 3 * c) / 8
        gp = I.of(3) / 8
        m = (8 + 12 * c - 9 * c**3 - 3 * c**4) / 16
        mp = (12 - 27 * c * c - 12 * c**3) / 16
        mpp = (-54 * c - 36 * c * c) / 16
        n = t * t * (1 - 3 * c**4 / 4) - (1 - p * g) ** 2
        d = p * (g * (1 - p * g) - t * m)
        np = -3 * t * t * c**3 + 2 * p * gp * (1 - p * g)
        dp = p * (gp * (1 - 2 * p * g) - t * mp)
        npp = -9 * t * t * c * c - 2 * (p * gp) ** 2
        dpp = p * (-2 * p * gp**2 - t * mpp)
        return n, d, np * d - n * dp, npp * d - n * dpp

    c = bracket("0.741816045741481229846689593451089323071321987", lambda v: data(v)[2])
    n, d, _, derivative = data(c)
    assert n.lo > 0 and d.lo > 0 and derivative.hi < 0
    mu = n / d
    mu.inside(90670889, 90670890, 10**9)
    return t, p, mu, c


def original():
    def s(c):
        return (9 * c * c + 2 * c**3 - 4) / (1 - 2 * c**3)

    def f(c):
        a = s(c)
        return (
            -(a**3) + a * a + 14 * a + 12 + 6 * (a + 4) * c - 18 * c**3 - 3 * (a + 1) * c**4
        )

    c = bracket("0.716964574611721728563374152605627540188726923", f)
    a = s(c)
    a.inside(51860362327981040, 51860362327981041, 10**16)
    return 2 / a, 16 / (a * (a - 1)), I.of(1), c


def relaxed():
    def s(c):
        return 1 + (4 - 3 * c**4).root() / c**3

    def f(c):
        a = s(c)
        return a * (a - 1) - 10 - 6 * c - (a - 1) ** 2 * c**3

    c = bracket("0.747057043918962442914951454952781201538108456", f)
    a = s(c)
    a.inside(51994838701964090, 51994838701964091, 10**16)
    return 2 / a, 16 / (a * (a - 1)), I.of(0), c


def constants(t, p, mu, c):
    # The maximizing second harmonic C = t D + (p mu/2) m0^2.
    u = (1 - c * c).root()
    x, y = 2 * c * c - 1, 2 * c * u
    re = t * (1 + 6 * x - 3 * (x * x - y * y)) / 8 + p * mu * (1 + 6 * c + 9 * x) / 32
    im = t * (6 * y - 6 * x * y) / 8 + p * mu * (6 * u + 9 * y) / 32
    assert re.lo > 0 and im.lo > 0
    ca2 = re / (re**2 + im**2).root()
    ca = ((1 + ca2) / 2).root()
    sa = ((1 - ca2) / 2).root()
    m1, m2 = ca * c + sa * u, ca * u - sa * c
    assert m1.lo > 0 and (3 * m2 - sa).lo > 0
    assert (7 * c - 5).lo > 0 and (3 - 4 * c).lo > 0
    assert (25 * (1 - c) * u - 4).lo > 0
    assert x.lo > 0 and (3 - 25 * x).lo > 0 and (100 * y - 99).lo > 0
    a, b = 2 * m1 * m2 / y, 2 * ca * sa / y
    assert a.lo > 0 and b.lo > 0 and (7 - 5 * (a + b)).lo > 0 and (5 * a * b - 2).lo > 0
    assert (1 - a * a - b * b).lo > 0
    return (ca, m1, ca * x + sa * y), (-sa, m2, ca * y - sa * x)


ZERO = I.of(0)


def divide(a, b):
    return a / b if b.sign() == 1 else (-a) / (-b)


def solve(L, rhs):
    a = [r + [x] for r, x in zip(L, rhs, strict=True)]
    dim = len(a)
    for i in range(dim):
        k = max(range(i, dim), key=lambda h: abs(a[h][i].lo + a[h][i].hi))
        a[k], a[i] = a[i], a[k]
        a[i] = [divide(t, a[i][i]) for t in a[i]]
        for h in range(dim):
            if i == h:
                continue
            a[h] = [x - a[h][i] * y for x, y in zip(a[h], a[i], strict=True)]
    return [r[-1] for r in a]


G = range(4)
D = list(product(G, repeat=2))
P = [(0,) + p for p in permutations((1, 2, 3))]


def h(a, b):
    return 1 if not a or not b or a == b else -1


@lru_cache(None)
def code(t, v):
    # Canonical scalar with simultaneous permutation fixing 0
    if t == "N":
        i, j, k, l = v
        R = [(v, 1), ((k, l, i, j), 1)]
    elif t == "d":
        R = [(v, 1)]
    else:
        a, b = v[-2:]
        z = -h(*v[:2]) if t == "E" else 1
        R = [(v, 1), (v[:-2] + (b, a), z)]
    y = [(tuple(p[i] for i in w), z) for p in P for w, z in R]
    x, s = min(y)
    return (t, x), (0 if s < 0 and (x, 1) in y else s)


def indices():
    # Build the 104 orbits from the variable definitions, without using
    # their order of occurrence in any evaluated expression.
    result = {}
    for t, n, size in zip("CLWdNE", (2, 4, 3, 2, 4, 4), (4, 35, 11, 3, 31, 20), strict=True):
        reps = set()
        for word in product(G, repeat=n):
            if t == "d" and word[0] == 0:
                continue
            key, r = code(t, word)
            if r:
                reps.add(key)
        assert len(reps) == size
        for key in sorted(reps):
            result[key] = len(result)
    return result


ORDER = indices()


def forms(params, t, p, mu):
    def get(t, *v):
        k, r = code(t, v)
        if r == 0:
            return ZERO
        return params[ORDER[k]] * r

    g = p * (1 - mu / 2)
    C = [[get("C", i, j) for j in G] for i in G]
    L = [[[[get("L", a, b, i, j) for j in G] for i in G] for b in G] for a in G]
    W = [[[get("W", a, i, j) for j in G] for i in G] for a in G]
    shift = [[0 if not n else get("d", n, j) for j in G] for n in G]
    M = [
        [W[i][j][l] if i == k else shift[i ^ k][j] if j == l else 0 for k, l in D]
        for i, j in D
    ]
    N = [[get("N", i, j, k, l) for k, l in D] for i, j in D]
    # Four free-mass identities, for the trace and three differences.
    vals = [
        sum(C[i][i] for i in G)
        + sum(L[b][i][j][j] for b in G for i, j in D)
        + sum(W[i][j][j] for i, j in D)
        - 1
        + g / 4,
        sum(C[i][i ^ 1] + 4 * shift[1][i] for i in G) + g / 8,
    ]
    for i, j in [(0, 1), (1, 2)]:
        vals.append(sum(L[b][a][i][j] for b, a in D) + sum(W[a][i][j] for a in G) + g / 32)

    # The rectangular off-diagonal block in K_b.
    def cross(b, n, j, l):
        base = (
            (t / 2 if n == 0 and j == l == b else ZERO)
            + (p * mu / 16 if b == j == l == 0 else ZERO)
            + (p * mu / 64 if n == 0 else ZERO)
        )
        freq = sum(h(i, b) * N[4 * (i ^ n) + j][4 * i + l] for i in G)
        return -(base + freq) / 2 + get("E", b, n, j, l)

    mats = []
    for b in (0, 1):
        B = [[cross(b, n, j, l) for j, l in D] for n in G]
        R = [C[n] + B[n] for n in G] + [
            [B[u][4 * i + j] for u in G] + [L[b][i][j][l] if i == k else 0 for k, l in D]
            for i, j in D
        ]
        mats.append(R)
    for z in [1, -1]:
        mats.append([[a + z * b for a, b in zip(c, d)] for c, d in zip(M, N)])
    return mats, vals


def directions(x, y):
    # Null vectors of K0, K1, M+N, M-N.
    out = []
    for b in (0, 1):
        pair = []
        for v, sgn in [(x, 1), (y, -1)]:
            seq = [v[(i != 0) + (j != 0)] for i, j in D]
            R = [sum(h(b, j) * seq[4 * j + (j ^ n)] for j in G) / 4 for n in G]
            pair.append(R + [sgn * e for e in seq])
        out.append(pair)
    out.extend([[[v[(i != 0) + (j != 0)] for i, j in D]] for v in (x, y)])
    return out


def loc():
    return [
        [0, 1, 4, 5, 8, 9, 10],
        [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15],
        [0, 1, 4, 5, 6],
        [0, 1, 4, 5, 6],
    ]


def vecform(q, ds):
    return [
        sum(a * b for a, b in zip(M[i], v))
        for M, T, rs in zip(q, ds, loc())
        for v in T
        for i in rs
    ]


def model(params, x, y, t, p, mu):
    mats, vals = forms(params, t, p, mu)
    return mats, vals + vecform(mats, directions(x, y))


def derivatives(x, y):
    # Residual equations for stationarity, omitting the common factor two.
    # Assemble value, alpha, theta A, theta B and the two symmetries.
    # Return the symmetries first, as in the paper.
    D0 = directions(x, y)
    L = [[], [], [], [], [], []]
    rt = loc()
    for a in range(4):
        b = a if a < 2 else 0
        wt = 3 if a == 1 else 1
        for part, var in enumerate(D0[a]):
            if a <= 1:
                vx = y if part == 0 else [-i for i in x]
                sy = 1 if part == 0 else -1
                dx = [i * v for i, v in enumerate(vx)]

                def seq(v):
                    return [v[(i != 0) + (j != 0)] for i, j in D]

                def rf(v):
                    w = seq(v)
                    return [sum(h(b, i) * w[4 * i + (i ^ n)] for i in G) / 4 for n in G]

                al = rf(vx) + [sy * e for e in seq(vx)]
                ta = [-e for e in rf(dx)] + [0] * 16
                tb = [0] * 4 + [-sy * e for e in seq(dx)]
                sy0 = [sy * e for e in D0[a][1 - part]]
                mult = (
                    [1, 3, 1, 3, 3, 3, 6]
                    if b == 0
                    else [1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2]
                )
            else:
                vx = y if a == 2 else [-i for i in x]
                al = [vx[(i != 0) + (j != 0)] for i, j in D]
                ta = [-e if i else 0 for (i, j), e in zip(D, al)]
                tb = [-e if j else 0 for (i, j), e in zip(D, al)]
                mult = [1, 3, 3, 3, 6]
            for l, idx in enumerate(rt[a]):
                for j, zz in enumerate((var, al, ta, tb)):
                    L[j].append(wt * mult[l] * zz[idx])
                for i in G[:2]:
                    L[4 + i].append(mult[l] * sy0[idx] if a == i else 0)
    return L[4:] + L[:4]


OMIT = [6, 22, 32, 35, 44, 46]
FREE = [
    0,
    1,
    2,
    4,
    6,
    8,
    9,
    11,
    14,
    18,
    21,
    25,
    27,
    34,
    36,
    39,
    40,
    41,
    43,
    44,
    46,
    48,
    51,
    53,
    56,
    58,
    60,
    61,
    62,
    66,
    67,
    71,
    73,
    74,
    77,
    78,
    79,
    80,
    81,
    83,
    84,
    85,
    87,
    88,
    90,
    91,
    92,
    93,
    94,
    96,
    97,
    98,
    100,
    101,
    102,
    103,
]
COEFF = [
    [
        2319501,
        -329445,
        275164,
        1562549,
        5708,
        7783,
        -5721,
        5866,
        264,
        135405,
        9569,
        553498,
        8863,
        -16914,
        4779,
        288680,
        195297,
        180032,
        100524,
        -12550,
        37552,
        35398,
        19578,
        -279227,
        -5720,
        -160572,
        -9529,
        9274,
        -5762,
        3971,
        -38340,
        -22451,
        -7833,
        13548,
        -19345,
        9584,
        4039,
        -10361,
        16444,
        13291,
        33579,
        -5438,
        872,
        -188494,
        115642,
        3391,
        1718,
        -16771,
        27126,
        8135,
        13736,
        189113,
        -5137,
        6659,
        1135,
        -3112,
    ],
    [
        1973878,
        -312923,
        244072,
        1002644,
        11107,
        5424,
        -5165,
        6408,
        52,
        126584,
        9982,
        477251,
        8438,
        -10989,
        3503,
        107074,
        75139,
        143534,
        98752,
        51587,
        152813,
        136208,
        67723,
        -97658,
        -11213,
        -85031,
        1809,
        -203,
        -6501,
        5444,
        -20016,
        -13591,
        -5171,
        -36267,
        -19802,
        12481,
        45337,
        14228,
        12428,
        25517,
        50126,
        -8603,
        3217,
        -146748,
        88764,
        6798,
        604,
        -18853,
        13629,
        2880,
        16205,
        200324,
        -9962,
        10514,
        3835,
        -1564,
    ],
    [
        1899684,
        -302489,
        224284,
        941525,
        12263,
        5686,
        -4815,
        5086,
        90,
        113067,
        9083,
        468353,
        9135,
        -10706,
        3496,
        84724,
        64129,
        145540,
        107777,
        66612,
        174613,
        159087,
        80513,
        -78370,
        -10912,
        -78954,
        1810,
        -6360,
        -4693,
        5303,
        -20058,
        -10828,
        -4745,
        -43837,
        -18188,
        10173,
        51793,
        20193,
        10350,
        28561,
        53730,
        -9908,
        1497,
        -136122,
        87202,
        8657,
        -335,
        -18133,
        11193,
        1382,
        15524,
        192804,
        -12199,
        9680,
        4257,
        -397,
    ],
]


def check(case, row):
    t, p, mu, c = case()
    x, y = constants(t, p, mu, c)
    ds = directions(x, y)
    signs = derivatives(x, y)
    null = [[I.of(line[j]) for j in OMIT] for line in signs]
    # Prove nonsingularity on the six omitted coordinates.
    solve(null, [ZERO] * 6)
    vv = [ZERO] * 104
    for i, a in zip(FREE, row, strict=True):
        vv[i] = I.of(a) / 10000000
    picked = [j for j in range(104) if j not in FREE]
    test = [i for i in range(54) if i - 4 not in OMIT]

    def ev(v):
        forms, vals = model(v, x, y, t, p, mu)
        return [I.of(vals[m]) for m in test]

    # Evaluate the affine system at zero and on the remaining basis.
    a = ev(vv)
    M = []
    for i in picked:
        w = vv.copy()
        w[i] = I.of(1)
        M.append([z - u for z, u in zip(ev(w), a)])
    sol = solve([list(r) for r in zip(*M)], [-u for u in a])
    assert max(z.hi - z.lo for z in sol) * 10**34 < SCALE
    print(case.__name__, "6 and 48 pivots exclude zero. Solution widths below 10^-34.")
    for i, a in zip(picked, sol):
        vv[i] = a
    Q, r = model(vv, x, y, t, p, mu)
    assert all(z.lo <= 0 <= z.hi for z in r)
    # The exact nulls use the derivative argument, independently of
    # this interval check for the four positive rank updates.
    for H, U in zip(Q, ds):
        n = len(H)
        g = range(n)
        V = [
            [
                I.of(H[i][j]) + sum(q[i] * q[j] for q in U) / 16 - I.of(int(i == j)) / 100000
                for j in g
            ]
            for i in g
        ]
        piv = []
        for h in g:
            p = V[h][h]
            assert p.lo > 0, (n, h, p.lo, p.hi)
            piv.append(p.lo)
            for i in range(h + 1, n):
                k = V[i][h] / p
                for j in range(h + 1, n):
                    V[i][j] -= k * V[h][j]
        print("pivots", n, "min floor x 1e6", min(piv) * 10**6 // SCALE, flush=True)


if __name__ == "__main__":
    for fun, row in zip((original, contact, relaxed), COEFF, strict=True):
        check(fun, row)
