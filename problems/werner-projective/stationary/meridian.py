"""Recover secant controls by interpolation. Use two phases for graph norms."""

from fractions import Fraction as R
from functools import lru_cache
from math import comb, factorial, isqrt, lcm

import geometry as geo

TRUNCATE = 30
GRID = 1 << 62


def verify(condition, info):
    if not condition:
        raise ArithmeticError(info)


def adjoint(A):
    return list(zip(*A, strict=True))


def project(A, B):
    return [
        [sum(a * b for a, b in zip(v, w, strict=True) if a and b) for w in B] for v in A
    ]


def eye(m):
    return [[R(j == k) for k in range(m)] for j in range(m)]


def modes():
    matrices = []
    for m, T in enumerate(geo.channels()):
        change = []
        for n, f in zip(geo.ODD, geo.POLY, strict=True):
            change.append(
                [
                    ((-(2 * j + 1) * f[2 * j + 1] / n) if m % 2 else f[2 * j + 1])
                    if 2 * j + 1 <= n
                    else R(0)
                    for j in range(6)
                ]
            )
        A = project(adjoint(change), adjoint(T))
        matrices.append(project(A, adjoint(change)))
    mod = eye(6)
    mod[0][0] = R(0)
    matrices.append(project(project(mod, adjoint(matrices[1])), mod))
    return matrices


def basis(m):
    a = []
    for k in range(TRUNCATE):
        r = []
        for j in range(6):
            if m % 2 or m == 12:
                l = k // 2 - j
                v = (
                    R(-comb(2 * l, l), 4**l * (2 * l - 1))
                    if k % 2 == 0 and l >= 0
                    else R(0)
                )
            else:
                v = R(k == 2 * j + 1)
            r.append(v)
        a.append(r)
    return a


def pull(m, a):
    q = basis(m)
    return project(project(q, adjoint(a)), q)


def lagrange(n):
    # Lagrange polynomials on equispaced nodes j/n, represented homogeneously
    # in x and 1-x, with the common factor n! times an lcm.
    a = []
    unit = lcm(*(comb(n, k) for k in range(n + 1)))
    for j in range(n + 1):
        p = [1]
        for l in range(n + 1):
            if l == j:
                continue
            p = [(n - l) * x - l * y for x, y in zip([0] + p, p + [0], strict=True)]
        h = (-1) ** (n - j) * comb(n, j)
        a.append([h * z * (unit // comb(n, i)) for i, z in enumerate(p)])
    return adjoint(a)


def values(t, p):
    x = 2 * t * p
    d = p * p + t * t
    r = p * p - t * t
    return [x ** (2 * i) * d ** (10 - 2 * i) * q for q in (x, r) for i in range(6)]


def sample(t, p, u, b):
    h = (p * p + t * t) ** 10
    k = (b * b + u * u) ** 10
    v = [2 * (p * b - t * u) * h * k]
    for x, y in zip(values(t, p), values(u, b), strict=True):
        a = x * k * (b * b + u * u) - y * h * (p * p + t * t)
        num, rem = divmod(a, t * b - u * p)
        verify(not rem, "equispaced value")
        v.append(num)
    return v


def secants():
    n = 21
    T = lagrange(n)
    for k in range(4):
        c = [
            [sample(i + k * n, 4 * n, 92 * (2 * j - n), 1000 * n) for j in range(n + 1)]
            for i in range(n + 1)
        ]
        net = []
        for coord in range(13):
            b = [[x[coord] for x in r] for r in c]
            net.append(project(project(T, adjoint(b)), T))
        for line in zip(*net, strict=True):
            for c0 in zip(*line, strict=True):
                verify(
                    c0[0] > 0 and max(map(abs, c0)) <= 20 * c0[0], "positive weights"
                )
                yield c0


def push(v, a, quarter):
    # Multiply the two-channel Fourier array by twice the graph height.
    # Keys are the harmonic and the antisymmetric parity. Values are
    # Gaussian integers represented by two integers.
    o = {}

    def add(m, e, x, y):
        if x or y:
            l, k = o.get((m, e), (0, 0))
            o[m, e] = l + x, k + y

    for (m, e), (x, y) in v.items():
        add(m + 3, 1 - e, a * x, a * y)
        add(m - 3, 1 - e, a * x, a * y)
        if quarter:
            add(m + 5, e, -y, x)
            add(m - 5, e, y, -x)
        else:
            add(m + 5, e, x, y)
            add(m - 5, e, x, y)
    return o


def fit(y):
    # Recover coefficients of a polynomial in a^2 from a=0,1,...
    n = len(y)
    a = [R(0)] * n
    for j, t in enumerate(y):
        p = [1]
        d = 1
        for i in range(n):
            if i == j:
                continue
            d *= j * j - i * i
            p = [x - i * i * b for x, b in zip([0] + p, p + [0], strict=True)]
        a = [x + k * t / d for x, k in zip(a, p, strict=True)]
    return a


def materialize(C):
    field = [R(u) for u in geo.FIELD]
    l = lcm(
        *(R(v).denominator for a in C for r in a[:14] for v in r[:14]),
        *(x.denominator for x in field),
    )
    l *= factorial(14) ** 2
    mats = [[[int(l * v) for v in r[:14]] for r in a[:14]] for a in C]
    f = [int(l * t) for t in field] + [0, 0, 0]

    def entry(k, m, p, q):
        if abs(m) > 11:
            return 0
        return (-1) ** k * mats[12 if abs(m) == 1 and k == 0 else abs(m)][p][q]

    score = [[] for _ in range(7)]
    both = []
    for phase in (False, True):
        res = [[[] for _ in range(7)] for b in range(2)]
        for a in range(14):
            W = [{(0, 0): (1, 0)}]
            for _ in range(14):
                W.append(push(W[-1], a, phase))
            for j in range(7):
                n = 2 * j + 2
                d = n - 1
                if not phase and a <= j + 1:
                    # Integrate the kernel directly between the two graphs.
                    e = -(2 * f[d] // n) * W[n].get((0, 0), (0, 0))[0]
                    for p in range(n - 1):
                        q = n - 2 - p
                        for (m, k), (u, v) in W[p + 1].items():
                            if abs(m) > 11:
                                continue
                            x, y = W[q + 1].get((m, k), (0, 0))
                            z = entry(k, m, p, q)
                            verify(
                                z % ((p + 1) * (q + 1)) == 0, "score common denominator"
                            )
                            e += (z // ((p + 1) * (q + 1))) * (u * x + v * y)
                    score[j].append(R(e, l * 2**n))
                if a > d:
                    continue
                # Horner evaluation for the restrictions of the two fields.
                T = {(0, 0): (-f[d], 0)}
                for q in range(d):
                    p = d - q - 1
                    T = push(T, a, phase)
                    for (m, k), (u, v) in W[q + 1].items():
                        if abs(m) > 11:
                            continue
                        z = entry(k, m, p, q) // (q + 1)
                        x, y = T.get((m, k), (0, 0))
                        T[m, k] = x + u * z, y + v * z
                sq = [0, 0]
                for (m, k), (u, v) in T.items():
                    if (abs(m), k) in ((3, 1), (5, 0)):
                        continue
                    sq[int((abs(m), k) != (7, 1))] += u * u + v * v
                for b, v in enumerate(sq):
                    res[b][j].append(R(2 * v, l * l * 4**d))
        both.append(
            [
                [
                    max(t / comb(2 * j + 1, k) for k, t in enumerate(fit(row)))
                    for j, row in enumerate(vec)
                ]
                for vec in res
            ]
        )
    return [fit(row) for row in score], [
        [max(x, y) for x, y in zip(a, b, strict=True)]
        for a, b in zip(*both, strict=True)
    ]


def floor(q):
    return q.numerator // q.denominator


def ceil(q):
    return -floor(-q)


def radical(q):
    verify(q >= 0, "square root")
    return R(1 + isqrt(floor(q * GRID**2)), GRID)


def power_bounds(energy, T, budget):
    n = 8
    # A bivariate power polynomial on [0,1]^2, collecting all positive
    # coefficients after recentering on smaller squares.
    a = [[R(0)] * n for _ in range(n)]
    for i, r in enumerate(energy, 1):
        for k, v in enumerate(r):
            for t in range(i - k + 1):
                a[i][k + t] += v * T**i * (-1) ** t * comb(i - k, t)
    d = lcm(*(q.denominator for row in a for q in row), budget.denominator)
    a = [[int(q * d) for q in row] for row in a]

    def half(ray):
        p = [v << (n - i - 1) for i, v in enumerate(ray)]
        return p, [
            sum(v * comb(i, j) for i, v in enumerate(p) if i >= j) for j in range(n)
        ]

    def test(c, t, l):
        if sum(max(0, w) for r in c for w in r) < t:
            return
        verify(l < 24, "subdivision of graph energy")
        for b in zip(*(half(r) for r in c), strict=True):
            test(adjoint(b), t << (n - 1), l + 1)

    test(a, int(budget * d), 0)


@lru_cache(None)
def scalar():
    M = modes()
    F = geo.FIELD[1::2]
    check = R(36280087644741, 52428800000000)
    verify(geo.HEIGHT == check, "reference score")
    C = [pull(m, a) for m, a in enumerate(M)]
    costs, rhs = materialize(C)
    limit = max(sum(abs(x) for row in a for x in row) for a in M)
    r = R(9, 50)
    tail = limit * r**TRUNCATE * (TRUNCATE + 1) / (1 - r) ** 2
    bound = R(1, 10**11)
    verify(
        tail < bound and 120 * limit * r**TRUNCATE / (1 - r) < bound,
        "analytic remainder",
    )
    b = [R(0)] * (TRUNCATE + 1)
    v = b.copy()
    for k in range(TRUNCATE):
        for i in range(k + 1):
            h = max(abs(a[i][k - i]) for a in C)
            b[k] += h
            v[k + 1] += R(h, k - i + 1)

    def rem(t):
        return sum(v[i] * t**i for i in range(15, len(v))) + bound * t

    z = R(2, 25)
    fixed = (
        sum(row[0] * z ** (2 * j) for j, row in enumerate(costs, 1)) - rem(z) * z / 8
    )
    verify(fixed > R(245, 10**9), "pure mode comparison")
    for x, budget in [(R(1, 250), R(18, 10**8)), (R(2, 125), R(6, 10**7))]:
        t = radical(2 * x)
        power_bounds(costs, x, budget - rem(t) * t / 8)
    verify(
        check + R(6, 10**7) + R(115, 10**7) < R(173, 250)
        and R(18, 10**8) + R(64, 10**9) < fixed,
        "end values",
    )
    verify(
        max(
            -C[1][0][0],
            C[12][0][0],
            C[3][0][0],
            -C[5][0][0],
            C[7][0][0],
            abs(C[9][0][0]),
            abs(C[11][0][0]),
        )
        < R(29, 100),
        "complement",
    )
    verify(-C[7][0][0] < R(662, 1000) and b[2] < R(706, 100), "leading terms")
    v2, v4, v10 = (C[m][1][1] for m in (2, 4, 10))
    s = C[7][2][0]
    verify(max(-v2, v4 + v10) / 4 - s < R(28, 100), "diagonal")
    verify((R(46, 10) - abs(s) - max(abs(a[2][0]) for a in C)) > 0, "coupling sign")
    verify(
        max(v2 * v2, v4 * v4 + v10 * v10) / 2
        < (R(46, 10) - abs(s) - max(abs(a[2][0]) for a in C)) ** 2,
        "off diagonal",
    )
    print(
        "Second graph calculation passed with two phases and a pure fifth harmonic.",
        flush=True,
    )
    return M, F, b, rem, [[radical(t) for t in row] for row in rhs], bound
