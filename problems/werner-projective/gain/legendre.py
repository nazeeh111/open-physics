"""Direct power moments, Christoffel weights and Legendre recurrences."""

import json
from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ORIGINAL = [
    F(a, 10**15)
    for a in (
        -677120330488512,
        483849243727984,
        -249662042304690,
        85138888812188,
        -7551814167267,
        -9832431134753,
        4823648804361,
        -1709154049270,
        2285278736,
        -1344034909000,
    )
]
FLOORS = [
    1000003068136,
    1000018193159,
    1000045076801,
    1000083421887,
    1000132929009,
    1000193296174,
    1000264218596,
    1000345388508,
    1000436494971,
    1000537223693,
    1000647256837,
]
C = [x * F(f, FLOORS[0]) for x, f in zip(ORIGINAL, FLOORS[1:], strict=True)]
CAP = F("0.692348517")
H = F("0.996494")
RHO = F("0.898")
ROOT70 = F("0.9994182859735758")
R = 10**60
N = 4096
L = 1026
PAD = 10**42  # 10^-18 in real units
A = 36 * R // 10**9
DP = 634 * R // 10**9
DM = 3965 * R // 10**10
G = 1000 * N * N


def need(v, message="failed comparison"):
    if not v:
        raise ArithmeticError(message)


def div(a, b):
    t, rem = divmod(a, b)
    need(rem == 0, "nonzero remainder")
    return t


def sqrt_up(v):
    need(v >= 0)
    return F(isqrt(v * 10**64 // 1) + 1, 10**32)


@lru_cache(None)
def powers(n):
    # Ascending even monomials of 2^n P_n.
    need(n % 2 == 0)
    x = comb(2 * n, n)
    r = [x]
    for j in range(n // 2):
        r.append(
            div(
                -r[-1] * (n - 2 * j) * (n - 2 * j - 1),
                2 * (j + 1) * (2 * n - 2 * j - 1),
            )
        )
    need(sum(r) == 2**n)
    return r[::-1]


def angular(b):
    k = 2 * (len(b) - 1)
    f = [0] * len(b)
    for j, x in enumerate(b):
        m = (4 * j + 1) * x * 2 ** (k - 2 * j)
        for i, y in enumerate(powers(2 * j)):
            f[i] += m * y
    square = [0] * (k + 1)
    for i, a in enumerate(f):
        for j, y in enumerate(f):
            square[i + j] += a * y
    # Common scale for all integrals of t^(2i) against this square.
    D = lcm(*range(1, 4 * k + 2, 2))
    ints = [D // (2 * j + 1) for j in range(2 * k + 1)]
    M = [sum(a * ints[j + i] for i, a in enumerate(square)) for j in range(k + 1)]
    need(
        M[0] > 0
        and M[0] == D * 4**k * sum((4 * i + 1) * x * x for i, x in enumerate(b))
    )
    a = [F(0)] * (2 * k + 3)
    for i in range(k + 1):
        a[2 * i] = F(sum(x * y for x, y in zip(powers(2 * i), M)), 2 ** (2 * i) * M[0])
    mu = F(M[1], M[0])
    need(a[0] == 1 and 3 * mu == 1 + 2 * a[2] and max(map(abs, a)) == 1)
    v = 0
    for i in range(k, -1, -1):
        v = v * H**2 + square[i] * ints[i]
    return a, mu, v * H / M[0]


def legendre(t):
    last, now = 0, R
    v = [now]
    for j in range(1, L + 1):
        last, now = now, ((2 * j - 1) * t * now - (j - 1) * R * last) // (j * R)
        v.append(now)
    return v


def zeroes(roots):
    need(len(roots) == 35)
    c = powers(70)

    def sign(t):
        s = 0
        for j in range(35, -1, -1):
            s = s * t * t + c[j] * R ** (70 - 2 * j)
        return s

    prev = R
    for x in roots:
        need(type(x) is int and 0 < x < x + 1 < prev)
        need(sign(x) * sign(x + 1) < 0)
        prev = x
    n = (1 - RHO) / ROOT70**2
    for t in (roots[0], roots[0] + 1):
        need(abs(n - (1 - RHO) * R**2 / (t * t)) < F(1, 10**14))
    return [-x for x in roots] + roots[::-1]


def expand(nodes, moments, mu):
    a = [int(x * R // 1) for x in moments] + [0]
    tilted = a[:]
    for j in range(1, L, 2):
        tilted[j] = (j * a[j - 1] + (j + 1) * a[j + 1]) // (2 * j + 1)
    tilt = [(k * tilted[k - 1] + (k + 1) * tilted[k + 1]) for k in range(L + 1)]
    center = mu * R // 1
    p = [0] * (L + 1)
    bias = [0] * (L + 1)
    polys = {}
    for i, t in enumerate(nodes):
        row = legendre(t)
        den = sum((2 * j + 1) * row[j] ** 2 for j in range(70))
        need(den >= R * R)
        weight = R**3 // den
        mass = [(2 * j + 1) * tilted[j] * row[j] * weight // R**2 for j in range(L + 1)]
        drift = []
        for j in range(L + 1):
            value = t * row[j] * weight * tilt[j] // R**3
            if j:
                value -= center * j * mass[j - 1] // ((2 * j - 1) * R)
            if j < L:
                value -= center * (j + 1) * mass[j + 1] // ((2 * j + 3) * R)
            drift.append(value)
            p[j] += mass[j]
            bias[j] += value
        polys[i] = (drift, mass)
    phi = [0] * (L + 1)
    J = [0] * (L + 1)
    for j in range(L + 1):
        if j % 2 == 0 and j >= 140:
            phi[j] = p[j] // (j * (j + 1))
        else:
            need(abs(p[j] - (R if j == 0 else 0)) < 10**22)
        if j % 2 and j >= 139:
            v = bias[j] // (2 * j + 1)
            J[j + 1] += v
            J[j - 1] -= v
        else:
            need(abs(bias[j]) < 10**22)
            bias[j] = 0
    return phi, J, bias, polys


def grid():
    def atan(d):
        return sum(
            (-1) ** k * (R // ((2 * k + 1) * d ** (2 * k + 1))) for k in range(100)
        )

    pi = 16 * atan(5) - 4 * atan(239)
    need(3141 * R < pi * 1000 < 3142 * R and 5**201 > R)
    t = []
    for i in range(N + 1):
        x = i * pi // (2 * N)
        s = R
        for k in range(58, 0, -1):
            s = R - x * x * s // (R * R * (2 * k - 1) * (2 * k))
        t.append(min(R, max(0, s)))
    return t


class Polynomial:
    def __init__(self, z):
        # theta derivatives by Legendre's equation and z P_l'(z).
        deriv = [0] * (L + 1)
        for j in range(L):
            deriv[j] = (2 * j + 1) * sum(z[j + 1 :: 2])
        d = [-j * (j + 1) * x for j, x in enumerate(z)]
        d[1] += deriv[0]  # z P_0(z) = P_1(z)
        for j in range(1, L):
            d[j - 1] += j * deriv[j] // (2 * j + 1)
            d[j + 1] += (j + 1) * deriv[j] // (2 * j + 1)
        # At theta=0 the exact second derivative is -P_l'(1) on each basis vector.
        need(2 * sum(d) == -sum(j * (j + 1) * x for j, x in enumerate(z)))
        need(sum(map(abs, z)) < 12 * R and sum(map(abs, d)) < 10**8 * R)
        self.z = z
        self.d = d
        self.extra = (
            309 * (sum(j**4 * abs(x) for j, x in enumerate(z)) + PAD) + G - 1
        ) // G
        self.cache = (-1, None)

    def node(self, i, q):
        if self.cache[0] != i:
            self.cache = (
                i,
                (
                    sum(map(int.__mul__, self.z, q)) // R,
                    sum(map(int.__mul__, self.d, q)) // R,
                ),
            )
        return self.cache[1]

    def band(self, i, left, right):
        u, v = self.node(i, left)
        y, z = self.node(i + 1, right)
        allowance = PAD + (309 * (max(abs(v), abs(z)) + PAD + self.extra) + G - 1) // G
        return (u, y, allowance)


def selections(raw):
    out = {}
    for i, first, second in raw:
        need(type(i) is int and 0 <= i < N and i not in out)
        for ids in (first, second):
            need(
                1 <= len(ids) == len(set(ids)) <= 70
                and all(type(j) is int and 0 <= j < 70 for j in ids)
            )
        out[i] = (first, second)
    return out


def gain(s, ids, part, bias):
    # Both ends of the permitted range for |F|/tau.
    def edge(k):
        total = sum(s * part[j][0][k] - part[j][0][2] for j in ids)
        mass = sum(part[j][1][k] + part[j][1][2] for j in ids)
        return 2 * total - max(-((-mass) // 400), s * bias[k] + bias[2])

    return min(edge(0), edge(1))


def calculate(raw, fields):
    phi, primitive, h, groups = fields
    f, j, b = map(Polynomial, (phi, primitive, h))
    sel = selections(raw)
    subset = sorted({t for pair in sel.values() for ids in pair for t in ids})
    yz = {t: tuple(map(Polynomial, groups[t])) for t in subset}
    cs = grid()
    left = legendre(cs[0])
    envelope = []
    used = 0
    margin = R
    for i in range(N):
        right = legendre(cs[i + 1])

        def bounds(poly):
            x, y, t = poly.band(i, left, right)
            return min(x, y) - t, max(x, y) + t

        if i == 3920:
            # Compare this latitude to the separate trigonometric implementation.
            drift, mass = groups[35]
            m = sum(x * y for x, y in zip(left, mass))
            l = sum(x * y for x, y in zip(left, drift))
            need(abs(m * 10**14 - 985241550105 * R**2) < R**2)
            need(abs(l * 10**14 + 44477772041 * R**2) < R**2)
        envelope.append(bounds(f))
        lo, hi = bounds(j)
        dist = max(0, hi - DP, -lo - DM)
        if dist:
            used += 1
            need(i in sel, ("missing", i, dist))
            bias = b.band(i, left, right)
            part = {
                t: tuple(V.band(i, left, right) for V in yz[t])
                for ids in sel[i]
                for t in ids
            }
            low = min(gain(s, ids, part, bias) for s, ids in zip([1, -1], sel[i]))
            sin = max(0, cs[N - i] - PAD)
            t = 4 * A * sin**2 * low
            need(
                low > 0 and dist**2 * 800 * R**2 < t, ("conditional gain", i, dist, low)
            )
            margin = min(margin, (t - dist**2 * 800 * R**2) * R // t)
        left = right
        if i % 1024 == 1023:
            print("Direct comparison through cell", i, flush=True)
    print(
        "Active cells", used, "lower relative slack in millionths", margin * 10**6 // R
    )
    high = 0
    square = mean = rim = rim2 = 0
    for i in reversed(range(N)):
        old = high
        high = max(old, envelope[i][1])
        s = cs[N - i - 1] + PAD
        if i < N - 1:
            # The equatorial level is constant on the sphere.
            rim += (high - old) * s
            rim2 += (high - old) * s * s
        dx = cs[i] - cs[i + 1] + 2 * PAD
        need(dx > 0)
        square += dx * (high - envelope[i][0]) ** 2
        mean += dx * high
    return sqrt_up(F(square, R**3)), F(mean, R**2), F(rim, R**2), F(rim2, R**3)


def test(data):
    nodes = zeroes(data["roots"])
    b = data["axes"]
    need(len(b) == 257 and all(type(x) is int for x in b))
    a, mu, outside = angular(b)
    print("Direct moments checked", flush=True)
    rad, avg, rim, rim2 = calculate(data["choices"], expand(nodes, a, mu))
    print(
        "Direct constants (upper, times 10^16)",
        [-(-v * 10**16 // 1) for v in (1 - mu, outside, rad, avg, rim, rim2)],
        flush=True,
    )
    return mu, outside, rad, avg, rim, rim2


if __name__ == "__main__":
    test(json.loads((ROOT / "test.json").read_bytes()))
