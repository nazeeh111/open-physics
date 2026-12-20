"""Independent replay in cosine coordinates, using the derivative weights."""

import json
from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path

BASE = Path(__file__).resolve().parent
S = 1 << 206
SMALL = F(1, 10**26)
GRID = 4096
DEG = 1026
EPS = S // 10**17
U = 10**60
VAL = 10**10


def validate(v):
    if not v:
        raise ArithmeticError("failed second angular comparison")


def recurrence(n, a, b, limit):
    # Coefficients of ((2n-1)t b - (n-1)a)/n. For the Gauss moments
    # multiplication by t is in R[t]/(P_70), with P_70 set to zero.
    step = []
    for j in range(limit):
        w = 2 * j + 3
        d = 2 * j - 1
        left = j * b[j - 1] if j and j <= len(b) else 0
        right = (j + 1) * b[j + 1] if j + 1 < len(b) else 0
        v = a[j] if j < len(a) else 0
        step.append(
            ((2 * n - 1) * (left * w + right * d) - (n - 1) * v * d * w) // (n * d * w)
        )
    return step


def gauss(L):
    a, b = [], [S]
    q = [S]
    for n in range(1, L + 1):
        a, b = b, recurrence(n, a, b, 70)
        q.append(b[0])
    # Every evaluation at a quadrature node has error < 70 n(n+1)/(2 S).
    validate(all(abs(v) <= 70 * 140**2 for v in q[1:140]))
    return q


def scalar_grid(t, end, value=S):
    a, b = 0, value
    yield b
    for i in range(1, end + 1):
        a, b = b, ((2 * i - 1) * t * b - (i - 1) * S * a) // (i * S)
        yield b


def density(numbers):
    m = 2 * (len(numbers) - 1)
    z = [0] * (m + 1)
    z[::2] = numbers
    B = max(map(abs, z))
    validate(0 < B < 10**17)
    a, b = [], [S * (2 * i + 1) * c for i, c in enumerate(z)]
    d = sum(x * y for x, y in zip(z, b))
    r = [S]
    for n in range(1, 2 * m + 1):
        a, b = b, recurrence(n, a, b, min(m + n + 1, 3 * m - n + 1))
        r.append(sum(x * y for x, y in zip(z, b)) * S // d if n % 2 == 0 else 0)
    # Scale S on the original coefficients. Each step adds less than
    # (m+n+1)/S pointwise, so each normalized moment has error < 2^-120.
    # The truncated rows agree with the full recurrence on the needed cone.
    x = F(996494, 10**6)
    ps = list(scalar_grid(x * S // 1, 2 * m + 1))
    v = sum(r[j] * (ps[j + 1] - ps[j - 1]) for j in range(2, 2 * m + 1, 2))
    return r + [0, 0], x + F(v, S * S) + SMALL


def weights(raw):
    validate(len(raw) == 35)
    previous = U
    tab = []
    for i, x in enumerate(raw):
        validate(type(x) is int and 0 < x < x + 1 < previous)

        def signed(v):
            a, b = 0, 1
            for j in range(1, 71):
                a, b = b, (2 * j - 1) * v * b - ((j - 1) * U) ** 2 * a
            return (-1) ** i * b

        validate(signed(x) < 0 < signed(x + 1))
        z = x * S // U
        p = list(scalar_grid(z, DEG))
        validate(abs(70 * p[69]) > S // 2)
        w = S * (S * S - z * z) // (70 * p[69]) ** 2
        validate(0 < w < S)
        tab.append((z, w, p))
        previous = x
    validate(abs(S - 2 * sum(w for x, w, p in tab)) < 10**22)
    return [
        (-x, w, [y if i % 2 == 0 else -y for i, y in enumerate(p)]) for x, w, p in tab
    ] + list(reversed(tab))


@lru_cache(None)
def central(j):
    return comb(2 * j, j)


@lru_cache(None)
def fourier(l):
    return tuple(
        (S if 2 * j == l else 2 * S) * central(j) * central(l - j) >> (2 * l)
        for j in range(l // 2 + 1)
    )


def convert(v):
    z = [0] * (DEG + 1)
    for n, c in enumerate(v):
        if not c:
            continue
        j = n
        for k in fourier(n):
            z[j] += c * k
            j -= 2
    return [t // S for t in z]


def globals_on_sphere(data):
    coefs = data["axes"]
    validate(len(coefs) == 257 and all(type(x) is int for x in coefs))
    a, tail = density(coefs)
    q = gauss(DEG)
    mu = (S + 2 * a[2]) // 3
    P = [0] * (DEG + 1)
    B = [0] * (DEG + 1)
    for j in range(140, DEG, 2):
        P[j] = a[j] * q[j] * (2 * j + 1) // (S * j * (j + 1))
    for j in range(139, DEG, 2):
        u, v = a[j - 1], a[j + 1]
        x, y = q[j - 1], q[j + 1]
        B[j] = (
            j * (j + 1) * (u - v) * (y - x) * S
            + (2 * j + 1) * (S - mu) * (j * u * x + (j + 1) * v * y)
        ) // ((2 * j + 1) * S**2)
    phi = convert(P)
    H = convert(B)
    # dJ/dtheta = -sin(theta) H. Fix the constant at the north pole.
    J = [0] * (DEG + 1)
    for k in range(1, DEG, 2):
        J[k + 1] += H[k] // (2 * (k + 1))
        if k > 1:
            J[k - 1] -= H[k] // (2 * (k - 1))
    J[0] = -sum(J)
    return a, mu, tail, phi, H, J


def times_cosine(c):
    out = [0] * len(c)
    for i, z in enumerate(c):
        out[abs(i - 1)] += z
        if i + 1 < len(c):
            out[i + 1] += z
    return [t // 2 for t in out]


def conditional(a, mu, table, j):
    x, w, p = table[j]
    c = [(2 * i + 1) * v for i, v in enumerate(a)]
    v = [t + u for t, u in zip(c, recurrence(1, [], c, len(c)))]
    # Fourier transform after latitude averaging. Subtract mu*z*M afterwards.
    M = convert([u * b * w // S**2 for u, b in zip(v, p)])
    tilted = convert(
        [u * b * w * x // S**3 for u, b in zip(recurrence(1, [], v, len(v)), p)]
    )
    L = [u - mu * b // S for u, b in zip(tilted, times_cosine(M))]
    if j == 35:
        # Independent spot check of a small conditional mass near the equator.
        t = circle()
        m = sum(u * t[(k * 3920) % (4 * GRID)] for k, u in enumerate(M))
        l = sum(v * t[(k * 3920) % (4 * GRID)] for k, v in enumerate(L))
        validate(abs(m * 10**14 - 985241550105 * S**2) < S**2)
        validate(abs(l * 10**14 + 44477772041 * S**2) < S**2)
    return M, L


def circle():
    # All cosines of integral multiples of pi/(2 GRID).
    scale = S * S
    h = [scale, 0]
    while len(h) < GRID + 1:
        full = h + [-u for u in h[-2::-1]]
        odd = [isqrt(scale * (scale + c) // 2) for c in full[1::2]]
        h = [y for t in zip(h[:-1], odd) for y in t] + [0]
    q = h + [-u for u in h[-2::-1]]
    result = [x // S for x in q + q[-2:0:-1]]
    validate(len(result) == 4 * GRID)
    return result


class Wave:
    def __init__(self, c):
        validate(sum(map(abs, c)) < 12 * S)
        self.terms = [(j, x, -j * j * x) for j, x in enumerate(c) if x]
        self.fourth = sum(abs(y) * j * j for j, x, y in self.terms) + EPS
        self.previous = None

    def sample(self, cosine, i):
        if self.previous is None or self.previous[0] != i:
            a = b = 0
            for j, x, y in self.terms:
                z = cosine[(j * i) % (4 * GRID)]
                a += x * z
                b += y * z
            self.previous = (i, a // S, abs(b // S))
        return self.previous[1:]

    def interval(self, cosine, index):
        b, n = self.sample(cosine, index + 1)
        a, m = self.sample(cosine, index)
        # (22/7)^2 / 32
        d = 392 * GRID**2
        curvature = max(m, n) + EPS + 121 * self.fourth // d + 1
        r = EPS + 121 * curvature // d + 1
        return min(a, b) - r, max(a, b) + r


def test(data):
    table = weights(data["roots"])
    a, mu, tail, phi, H, J = globals_on_sphere(data)
    print(
        "Recurrence moments",
        -(-(S - mu) * 10**16 // S),
        -(-tail * 10**16 // 1),
        flush=True,
    )
    cosine = circle()
    indices = {i: (u, v) for i, u, v in data["choices"]}
    validate(len(indices) == len(data["choices"]))
    for i, pair in indices.items():
        validate(type(i) is int and 0 <= i < GRID)
        for ids in pair:
            validate(
                len(set(ids)) == len(ids) > 0
                and all(type(k) is int and 0 <= k < 70 for k in ids)
            )
    tab = {}
    f, j = Wave(phi), Wave(J)
    high = 0
    err = avg = r1 = r2 = 0
    count = 0
    for i in range(GRID - 1, -1, -1):
        bottom, top = f.interval(cosine, i)
        high = max(high, top)
        width = cosine[i] - cosine[i + 1] + 4
        avg += high * width
        err += (high - bottom) ** 2 * width
        # Sum by parts, with no jump at the equator.
        last = cosine[GRID - i]
        first = cosine[GRID - i - 1]
        r1 += high * (first - last + 4)
        r2 += high * ((first + 2) ** 2 - max(0, last - 2) ** 2)
        if i == GRID - 1:
            r1 -= high * S
            r2 -= high * S * S
        lo, hi = j.interval(cosine, i)
        dist = max(0, hi * VAL - 6340 * S, -lo * VAL - 3965 * S)
        if dist:
            count += 1
            for s, ids in zip((1, -1), indices[i]):
                key = (s, tuple(ids))
                if key not in tab:
                    for k in ids:
                        if k not in tab:
                            tab[k] = conditional(a, mu, table, k)
                    M = [sum(t) for t in zip(*(tab[k][0] for k in ids))]
                    L = [s * sum(t) for t in zip(*(tab[k][1] for k in ids))]
                    # The two comparison polynomials, divided by four.
                    tab[key] = (
                        Wave([v // 2 - u // 1600 for u, v in zip(M, L)]),
                        Wave([v // 2 - s * b // 4 for b, v in zip(H, L)]),
                    )
                for q in tab[key]:
                    price = 4 * q.interval(cosine, i)[0]
                    left = dist**2 * 800 * 10**9 * S
                    right = 144 * VAL**2 * max(0, last - 2) ** 2 * price
                    if not left < right:
                        raise ArithmeticError(("cosine", i, s, price, lo, hi))
        if i % 1024 == 0:
            print("Cosine intervals down to", i, flush=True)
    ceil_norm = F(1 + isqrt(err * 10**56 // S**3), 10**28)
    vals = (F(mu, S) - SMALL, tail, ceil_norm, F(avg, S**2), F(r1, S**2), F(r2, S**3))
    print(
        "Cosine active",
        count,
        "upper times 10^16",
        [-(-v * 10**16 // 1) for v in (1 - vals[0],) + vals[1:]],
        flush=True,
    )
    return vals


if __name__ == "__main__":
    test(json.loads((BASE / "test.json").read_bytes()))
