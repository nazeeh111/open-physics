"""Exact spherical data, trigonometric polynomials and interpolation constants."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb
from math import factorial as fac

U = 10**12
L = (1, 3, 5, 7, 9, 11)
LAM = tuple(
    F(x, 10**8) for x in (100000000, -67987023, 49052272, -25632610, 9223060, -1777802)
)
PI = F(314159265358979323846264338327, 10**29)
T = 1 << 120
N = 68
DEG = 8
NODES = [F(i, 256) for i in (0, 10, 38, 79, 128, 177, 218, 246, 256)]


def need(ok, msg="invalid certificate"):
    if not ok:
        raise ValueError(msg)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def prod(a, b):
    z = [F(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            z[i + j] += u * v
    return z


def pad(p, d=12):
    need(len(p) <= d)
    return p + [F(0)] * (d - len(p))


def pol(l, m):
    # d^m P_l / dz^m
    z = [F(0)] * (l + 1 - m)
    for i in range((l - m) // 2 + 1):
        z[l - m - 2 * i] = F(
            (-1) ** i * fac(2 * l - 2 * i),
            2**l * fac(i) * fac(l - i) * fac(l - m - 2 * i),
        )
    return z


def coord(p, j):
    z = pad(p)
    c = [F(0)] * 6
    for a in reversed(range(6)):
        q = BASIS[j][a]
        c[a] = z[len(q) - 1] / q[-1]
        for i, b in enumerate(q):
            z[i] -= c[a] * b
    need(not any(z))
    return c


BASIS = [[pol(l, 0) for l in L], [[-u / l for u in pol(l, 1)] for l in L]]
H0 = [sum(t / (j + 1) for j, t in enumerate(p)) for p in BASIS[0]]


def upoly(s):
    return coord(
        [
            F((-1) ** (j // 2) * comb((s - 1) // 2, j // 2)) if j % 2 == 0 else F(0)
            for j in range(s)
        ],
        1,
    )


@lru_cache(None)
def kernel(m):
    A = [[F(0)] * 6 for _ in L]
    for l, q in zip(L, LAM):
        if l < m:
            continue
        p = pol(l, m)
        for _ in range(m // 2):
            p = prod(p, [1, 0, -1])
        a = coord(p, m % 2)
        d = q * F((2 * l + 1) * fac(l - m), fac(l + m))
        for i, x in enumerate(a):
            for j, y in enumerate(a):
                A[i][j] += x * y * d
    return A


def pd(A):
    r = [row.copy() for row in A]
    for i in range(6):
        need(r[i][i] > 0, "nonpositive pivot")
        for j in range(i + 1, 6):
            a = r[j][i] / r[i][i]
            for k in range(i + 1, 6):
                r[j][k] -= a * r[i][k]


def parse_E(data):
    need(len(data) == 4)
    out = []
    for x in data:
        need(len(x) == 21 and all(type(a) is int for a in x))
        M = [[F(0)] * 6 for _ in L]
        it = iter(x)
        for i in range(6):
            for j in range(i, 6):
                M[i][j] = M[j][i] = F(next(it), U)
        pd(M)
        out.append(M)
    return out


def psd(s, e, G0, G):
    need(s in (3, 5) and G0 > 0 and G > 0)
    u = upoly(s)
    for m in range(0, 12, s):
        for p in [1, -1]:
            M = e[2 * (m % 2) + (p < 0)]
            A = kernel(m)
            delta0 = G0 if m == 0 and p == 1 else F(0)
            delta = G if m == s and p == (1 if s == 5 else -1) else F(0)
            D = [
                [
                    M[i][j] - p * A[i][j] + delta0 * (i == j == 0) + delta * u[i] * u[j]
                    for j in range(6)
                ]
                for i in range(6)
            ]
            pd(D)


def trig():
    # cos(theta) Q^e_l(sin(theta)) or cos(theta) Q^o_l(sin(theta))
    # Sine for even m and cosine for odd m, frequencies 0,2,...12.
    out = []
    for j in range(2):
        for p in BASIS[j]:
            row = [F(0)] * 7
            for n, c in enumerate(p):
                if not c:
                    continue
                for i in range(n + 1):
                    for b in range(2 + j):
                        w = n - 2 * i + (1 + j) - 2 * b
                        if w < 0:
                            continue
                        d = c * F(
                            comb(n, i) * comb(1 + j, b) * (-1) ** (i + n // 2),
                            2 ** (n + 1 + j),
                        )
                        row[w // 2] += d * (1 + (w > 0))
            need(sum(map(abs, row)) <= 1)
            out.append(row)
    return out


B = trig()


def powers(h):
    # Half of the symmetric Laurent array. Keep parity i on the i-th power.
    full = [(j, c) for i, c in enumerate(h) if c for j in (2 * i + 1, -2 * i - 1)]
    deg = 2 * len(h) - 1
    a = [T]
    w = []
    for i in range(N + 1):
        w.append(a[:4] + [0] * max(0, 4 - len(a)))
        if i == N:
            break
        b = [0] * ((i + 1) * deg + 1)
        for j, c in full:
            for k in range((i + 1) % 2, len(b), 2):
                l = abs(k - j)
                if l < len(a):
                    b[k] += c * a[l]
        a = [x // (2 * U) for x in b]
    return w


@lru_cache(None)
def scalar_powers():
    # coefficients through h^N of the integrated trigonometric basis
    rows = []
    for b, row in enumerate(B):
        p = []
        for n in range(1, N + 1):
            if n % 2 != b // 6:
                p.append(F(0))
                continue
            coef = sum(c * (2 * k) ** (n - 1) for k, c in enumerate(row))
            p.append(coef * F((-1) ** ((n - 1) // 2), fac(n)))
        rows.append(p)
    return rows


def floor(q):
    return q.numerator // q.denominator


def ceil(q):
    return -floor(-q)


def moments(s, h, beta, gamma):
    need(1 <= len(h) <= 24 and sum(map(abs, h)) <= 11 * U // 10)
    need(all(type(x) is int for x in h))
    t = powers(h)
    D = []
    R = Y = value = F(0)
    u = upoly(s)
    for m in range(0, 12, s):
        p = m // s
        d = m % 2
        x = []
        for i in range(6):
            b = scalar_powers()[6 * d + i]
            z = sum(c * t[n][p] for n, c in enumerate(b, 1) if c) / T
            x.append((H0[i] if m == 0 else 0) - F(floor(z * T), T))
        if m == 0:
            R = x[0]
        if m == s:
            Y = -dot(x, u)
        A = kernel(m)
        facm = (1 + (m > 0)) * (-1 if s == 3 and d else 1)
        b = [facm * dot(row, x) for row in A]
        value += dot(b, x)
        if m == 0:
            b[0] -= beta / 2
        if m == s:
            b = [z + gamma * u0 for z, u0 in zip(b, u)]
        D.append(b)
        need(max(sum(abs(q) for q in row) for row in A) < 500)
        need(max(map(abs, x)) < 2)
    return R, Y, value, D


def bern(a, n):
    return [
        sum(F(comb(i, j), comb(n, j)) * t for j, t in enumerate(a[: i + 1]))
        for i in range(n + 1)
    ]


def bisect(v):
    a = [v[0]]
    b = [v[-1]]
    while len(v) > 1:
        v = [(x + y) / 2 for x, y in zip(v, v[1:])]
        a.append(v[0])
        b.append(v[-1])
    return a, b[::-1]


def interpolate():
    coeff = []
    for i, x in enumerate(NODES):
        q = [F(1)]
        for j, y in enumerate(NODES):
            if i != j:
                q = prod(q, [-y / (x - y), 1 / (x - y)])
        coeff.append(bern(q, DEG))
    p = [F(1)]
    for x in NODES:
        p = prod(p, [-x, 1])
    tree = [(bern(p, DEG + 1), coeff)]
    for _ in range(6):
        tree = [
            (a, list(b))
            for p, c in tree
            for a, b in zip(bisect(p), zip(*(bisect(u) for u in c)))
        ]
    sup = max(abs(x) for p, c in tree for x in p)
    leb = max(sum(map(abs, y)) for p, c in tree for y in zip(*c))
    need(sup < F(17, 10**6) and leb < 3, (float(sup), float(leb)))
    return list(map(list, zip(*coeff)))


def errors(h, D, nu, nvstep):
    # pi below is an upper enclosure
    pi = PI + F(1, 10**29)
    k = DEG + 1
    H = [
        sum(F(abs(c) * (2 * i + 1) ** j, U * fac(j)) for i, c in enumerate(h))
        for j in range(k + 1)
    ]
    L = H.copy()
    L[0] += pi / 2
    vx = []
    ux = []
    for n in range(7):
        w = [F(1)]
        for j in range(1, k + 1):
            w.append(sum(2 * n * l * H[l] * w[j - l] for l in range(1, j + 1)) / j)
        ux.append(prod(w, L)[: k + 1])
        vx.append(L[0] ** (k + 1) * (2 * n) ** k / fac(k))
    M = [
        [sum(abs(c) * ux[l][j] for l, c in enumerate(row)) for j in range(k + 1)]
        for row in B
    ]
    V = [sum(abs(c) * a for a, c in zip(vx, row)) for row in B]
    ud = vd = F(0)
    for p, z in enumerate(D):
        for i, c in enumerate(z):
            t = i + 6 * (p % 2)
            price = abs(c) + F(1, 10**15)
            vd += price * V[t]
            ud += price * sum(
                F(p ** (k - j), fac(k - j)) * M[t][j] for j in range(k + 1)
            )

    def both(x, y):
        a, b = x * (pi / (2 * nu)) ** k, y * nvstep**k
        return F(17, 10**6) * (a + b + 2 * min(a, b))

    return both(max(x[k] for x in M), max(V)), both(ud, vd)


def startup():
    bound = sum(F(12**k, fac(k)) for k in range(N + 1))
    leak = N * (2 * 47 * N + 1) * F(11, 10) ** N / T
    tail = F(11, 10) ** (N + 1) * 12**N / fac(N + 1)
    need(
        bound * leak + tail + F(1, T) < F(1, 10**19), (float(bound * leak), float(tail))
    )
    a = sum((-1) ** j * F(1, (2 * j + 1) * 5 ** (2 * j + 1)) for j in range(60))
    b = sum((-1) ** j * F(1, (2 * j + 1) * 239 ** (2 * j + 1)) for j in range(60))
    need(
        PI
        < 16 * a - 4 * b - F(1, 10**60)
        < 16 * a - 4 * b + F(1, 10**60)
        < PI + F(1, 10**29)
    )
    return interpolate()
