#!/usr/bin/env python3
"""Exact checks for the two trace forms with a commuting score. Python >= 3.10.

Run from any directory, with pairs.txt next to this file. The default
checks the face, both matrix orders, both endpoints and all signs. Use
--jobs 2 to let the two interpolation endpoints run concurrently.
One can develop the checks with --part face or --part interior.

Variables in the sparse calculation are h, j, u, k and s (called b).
In the dense calculation a block of consecutive signed coefficients
is stored as evaluation at a large power of two. See check_size.
"""

from argparse import ArgumentParser
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
from itertools import pairwise, product
from math import comb, lcm
from pathlib import Path


def require(value, message):
    if not value:
        raise ValueError(message)


# Kronecker indices for sparse products. The degree test in __mul__
# runs before each convolution, so no power carries to another index.
def loc(*powers):
    return sum(i << (6 * axis) for axis, i in enumerate(powers))


def idx(i):
    return tuple((i >> (6 * axis)) & 63 for axis in range(5))


def poly(a):
    return a if isinstance(a, Poly) else (Poly({0: a}) if a else Poly())


class Poly(dict):
    def degree(self):
        return tuple(map(max, zip(*(idx(t) for t in self)))) if self else (0,) * 5

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({i: other * v for i, v in self.items()}) if other else Poly()
        x, y = sorted((self, other), key=len)
        require(all(i + j < 64 for i, j in zip(x.degree(), y.degree())), "exponent overflow")
        result = {}
        pairs = y.items()
        for a, r in x.items():
            for b, s in pairs:
                result[a + b] = result.get(a + b, 0) + r * s
        return Poly({i: v for i, v in result.items() if v})

    __rmul__ = __mul__

    def __add__(self, other):
        result = Poly(self)
        for k, z in poly(other).items():
            t = result.get(k, 0) + z
            if t:
                result[k] = t
            else:
                result.pop(k, None)
        return result

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __pow__(self, n):
        return poly(1) if n == 0 else self if n == 1 else self * (self ** (n - 1))


h, j, u, k, b = [Poly({1 << (6 * i): 1}) for i in range(5)]


def divide(p, q):
    """Sparse exact division in descending lexicographic order."""
    from heapq import heapify, heappop, heappush

    d = max(q)
    queue = [-i for i in p]
    heapify(queue)
    live = set(p)
    rest = p.copy()
    out = Poly()
    while queue:
        i = -heappop(queue)
        a = rest.pop(i, 0)
        if not a:
            continue
        require(a % q[d] == 0 and all(x >= y for x, y in zip(idx(i), idx(d))), "division")
        z = out[i - d] = a // q[d]
        for e, f in q.items():
            if e == d:
                continue
            n = i - d + e
            require(all(x + y < 64 for x, y in zip(idx(i - d), idx(e))), "invalid shift")
            rest[n] = rest.get(n, 0) - f * z
            if n not in live:
                live.add(n)
                heappush(queue, -n)
    require(not any(rest.values()), "remainder")
    return out


def reduce_poly(p, factors, scale):
    for divisor, m in factors:
        if m:
            p = divide(p, divisor**m)
    require(all(v % scale == 0 for v in p.values()), "content")
    return {idx(i): z // scale for i, z in p.items()}


def matrices(c):
    """Scaled determinants at interpolation endpoint c in {0,1}."""
    H = h
    A = 1 + H
    d = j
    T = 1 - H
    X = 4 * (H - d * d)
    Z = 2 * d
    E = A + 4 * c * H
    L = 4 * c * (3 + H) - 2 * A
    # diagonal multiplied by 6 A^3, offdiag by 6 A^2 and stripped of sqrt X
    I = 6 * A**3
    J = 6 * A * A
    Z1 = J * Z
    Q = 3 * X * A * A
    M1 = I - 3 * Z * Z * A * A
    N1 = 4 * E * (H - d * d) * Z
    N2 = d * (3 * A * A + 2 * E)
    W0 = I - Q
    W2 = 4 * E * d * d
    W1 = I - Q - 12 * T * A * A - 12 * d * d * A * A + 4 * L * d * d * (H - d * d)
    P = 1 + u * u
    R0 = (1 + b * b) * u * u * Q * P
    R1 = (1 + b * b) * (I - M1 + u * u * (I - W1)) * P
    V0 = Q * u * u * P
    V1 = (b * b * (I - M1) + u * u * (I - W1) + 2 * b * u * (N1 - Z1)) * P
    # V2 scales by 6 A^2 P, D2 numerator is (6A^2+u^2 W2).
    # An extra factor A clears the remaining denominator in the mixed entry.
    U2 = J + u * u * W2
    V2 = A * u * u * (1 - b * b) * (J - W2) + 2 * b * u * (P * A * N2 - Z * U2)
    PP = A * (1 + u * u * b * b) + 2 * Z * u * b
    DD = A * (b * b + u * u) - 2 * Z * u * b

    def bot(m, n, w):
        return (
            I * (1 + u * u * b * b + k * k * (b * b + u * u)) + 2 * (1 - k * k) * Z1 * u * b
        ) * 2 - 4 * k * (b * (m - u * u * w) + u * (b * b - 1) * n)

    C0 = V0 + P * bot(I, Z1, W0)
    C1 = V1 + P * bot(M1, N1, W1)
    C2 = (
        V2
        + 2 * (PP + k * k * DD) * U2
        - 4 * k * P * A * (b * (J - u * u * W2) + u * (b * b - 1) * N2)
    )
    m = (2 * k * k - 1) ** 2
    # upper and V, C as described, offdiag times sqrt(X)
    V0 = A * V0
    V1 = A * V1
    C0 = A * C0
    C1 = A * C1
    R0 = A * R0
    R1 = A * R1
    # sparse determinant
    f1 = R0 * R1
    f2 = C0 * C1 - X * C2**2
    g1 = R1 * V0**2 + X * R0 * V2**2
    g2 = R0 * V1**2 + X * R1 * V2**2
    g3 = 2 * X * V2 * (R0 * V1 + R1 * V0)
    t = V0 * V1 - X * V2**2
    D4 = f1 * f2 - m * (g1 * C1 + g2 * C0 - g3 * C2) + m * m * t**2
    Y0 = 6 * A * A * T
    Y2 = -2 * T * (3 * A * A - 2 * E * (H - d * d))
    Ry = (1 + b * b) * (I - Y0 + u * u * (I - Y2)) * P * A
    Vy = (J * DD - b * b * Y0 - u * u * Y2) * P * A
    Cy = Vy + P * A * bot(Y0, 0, Y2)
    mix = 4 * k * (1 + b * b) * u * (3 * A * A - 2 * H * E) * A * P
    D5 = (f1 * C0 - m * g1) * (Ry * Cy - m * Vy**2) - f1 * Ry * X * mix**2
    return (
        reduce_poly(D4, [(X * u * u, 1), (A, 4 * (1 - c))], 64),
        reduce_poly(D5, [(X * u * u, 1), (A, 8 - 3 * c), (P, 3), (1 + b * b, 1)], 768),
    )


def zerox(c):
    d = j
    H = d * d
    A = 1 + H
    T = 1 - H
    Z = 2 * d
    E = A + 4 * c * H
    P = 1 + u * u
    nr = 1 + b * b
    R1 = H + u * u
    V1 = (b * d - u) ** 2
    C1 = (
        V1
        + A * (1 + u * u * b * b + k * k * (b * b + u * u))
        + 2 * (1 - k * k) * Z * u * b
        - 2 * k * b * (1 + u * u) * T
    )
    J = 6 * A * A
    N2 = d * (3 * A * A + 2 * E)
    W2 = 4 * E * d * d
    V2 = A * u * (1 - b * b) * (J - W2) + 2 * b * (P * A * N2 - Z * (J + u * u * W2))
    m = (2 * k * k - 1) ** 2
    p = 36 * A**6 * P**2 * (nr * R1 * C1 - m * V1**2) - m * R1 * V2**2
    return reduce_poly(p, [(1 + j * j, 2 * (1 - c))], 4)


# A packed polynomial evaluation. The low variable is D; before the
# second map its degree is at most 46. Each power of w starts 47 places
# after the last one. All operations use exact, signed Python integers.
WIDTH = 384
BASE = 1 << WIDTH
STRIDE = 47 * WIDTH
WBASE = 1 << STRIDE
FIRST = 1 << (WIDTH - 1)
LOW = BASE - 1
NCOEF = 115
ALL = FIRST * ((1 << (NCOEF * WIDTH)) - 1) // (BASE - 1)
DEPTH = 7


def check_size(p):
    # Bounds on the sum of absolute values, including all intermediate
    # binomial expansions before cancellation. 42 bounds the coefficient
    # norm of either homogeneous coordinate after substitution.
    for a, j0, i, r, g in p:
        require(0 <= a <= 14 and 0 <= j0 and 2 * a + j0 <= 30, "sphere degree")
        require(0 <= i <= 14 and 0 <= r <= 8 and 0 <= g <= 8, "angular degree")
    mass = sum(map(abs, p.values()))
    bound = mass * (2**44) * 42**8 * 2**38 * 2**76
    require(bound * 280 * 2 ** (8 * DEPTH) < FIRST // 2, "packed size")


def mul_a(v):
    # (1+2w)(1+D)^2+D^2
    t = v + (v << (WIDTH + 1)) + (v << (2 * WIDTH))
    return t + (v << (2 * WIDTH)) + (t << (STRIDE + 1))


def mul_b(v):
    # 2D(1+D)(1+w)
    t = (v << (WIDTH + 1)) + (v << (2 * WIDTH + 1))
    return t + (t << STRIDE)


@lru_cache(None)
def polar(g):
    # Coefficients in (A X-B u Y)^(8-g) (B u X+A Y)^g.
    # The powers of B and X are the first and second indices.
    out = defaultdict(int)
    for i in range(9 - g):
        for l in range(g + 1):
            m = 8 - g - i
            out[m + l, i + l] += comb(8 - g, i) * comb(g, l) * (-1) ** m
    return tuple((r, n, v) for (r, n), v in out.items() if v)


@lru_cache(None)
def rotate(n):
    # X^n Y^(8-n) at X=T+k, Y=1-kT.
    out = defaultdict(int)
    for a in range(n + 1):
        for f in range(9 - n):
            out[n - a + f, a + f] += comb(n, a) * comb(8 - n, f) * (-1) ** f
    return tuple((r, b, v) for (r, b), v in out.items() if v)


def first_map(p, sg):
    check_size(p)
    h0 = BASE**2 + WBASE * (1 + BASE) ** 2
    coeff = {}
    f = defaultdict(int)
    for (a, j0, i, r, g), z in p.items():
        if (a, j0) not in coeff:
            coeff[a, j0] = (
                h0**a
                * (1 + WBASE) ** (14 - a)
                * (sg * BASE) ** j0
                * (1 + BASE) ** (30 - 2 * a - j0)
            )
        f[i, r, g] += z * coeff[a, j0]
    del coeff
    y = defaultdict(int)
    for (i, r, g), v in f.items():
        powers = [v]
        for _ in range(8):
            powers.append(mul_a(powers[-1]))
        for l, n, s in polar(g):
            z = powers[8 - l]
            for _ in range(l):
                z = mul_b(z)
            y[i + l, r, n] += (sg**l * s) * z
    del f
    w = [0] * (23 * 17 * 9)
    for (i, r, n), v in y.items():
        for e, t, z in rotate(n):
            w[(i * 17 + r + e) * 9 + t] += z * v
    del y
    # For each of u,k send the argument to x/(1+x) and clear
    # the denominator at the indicated degree using Pascal addition.
    for n, step in ((22, 17 * 9), (16, 9)):
        for start in range(0, len(w), (n + 1) * step):
            for a in range(1, n + 1):
                for i in range(a, 0, -1):
                    j = start + i * step
                    for j0 in range(j, j + step):
                        w[j0] += w[j0 - step]
    return w


def columns(w):
    for a in range(23):
        x = []
        for i, z in enumerate(w):
            y = (z + WBASE // 2) >> STRIDE
            x.append(z - (y << STRIDE))
            w[i] = y
        yield a, x
    require(not any(w), "extra power of w")


def second_map(a, x):
    # w -> w/(1+D), U -> UD/(1+D), K -> K/(1+D),
    # T -> T(U+K)/(1+D+U+K). A separate polynomial in D is
    # obtained for each U,K,T coefficient.
    out = [[0] * 9 for _ in range(31 * 25)]
    for code, v in enumerate(x):
        if not v:
            continue
        i, r = divmod(code // 9, 17)
        t = code % 9
        z = v * (1 + BASE) ** (60 - a - i - r)
        z <<= WIDTH * i
        for l in range(8, t - 1, -1):
            g = z * comb(8 - t, l - t)
            pos = 25 * i + r + l
            for m in range(l + 1):
                out[pos + 24 * m][t] += comb(l, m) * g
            z += z << WIDTH
    return out


def unpack(z, i):
    return ((z + ALL) >> (i * WIDTH) & LOW) - FIRST


def unpack_all(z):
    return [unpack(z, i) for i in range(NCOEF)]


DEN = 2**26
WEIGHT = (280, 35, 10, 5, 4, 5, 10, 35, 280)
STRONG = tuple(((13 * NCOEF + 45) * 31 + 10) * 25 + r for r in (0, 24))


def split(v):
    """Left and reversed right controls on a bisection, scaled by 2^degree."""
    l, r = [], []
    while v:
        d = len(v) - 1
        l.append(v[0] << d)
        r.append(v[-1] << d)
        v = [a + b for a, b in pairwise(v)]
    return l, r


def controls(v):
    n = len(v) - 1
    d = [comb(n, i) for i in range(n + 1)]
    m = lcm(*d)
    return [x * (m // j) for x, j in zip(v, d)]


def nonnegative(a, alternative=None, depth=24, strict=False):
    """Check a >= 0 or alternative >= 0 at every point of the unit interval."""
    if min(a) >= int(strict) or (alternative is not None and min(alternative) >= 0):
        return True
    if not depth:
        return False
    for i in (0, -1):
        if a[i] < int(strict) and (alternative is None or alternative[i] < 0):
            return False
    aux = (None, None) if alternative is None else split(alternative)
    return all(nonnegative(b, c, depth - 1, strict) for b, c in zip(split(a), aux))


def unresolved(v, active, depth):
    """Packed Bernstein signs across the active D powers."""
    passed = active
    for a in v:
        passed &= a + ALL
        if not passed:
            break
    rem = active ^ passed
    if not rem or not depth:
        return rem
    l, r = split(v)
    return unresolved(l, rem, depth - 1) | unresolved(r, rem, depth - 1)


def sign(v, sg):
    return v if sg > 0 else [x * (-1 if i & 1 else 1) for i, x in enumerate(v)]


def index(i):
    w, j0 = divmod(i // 775, NCOEF)
    a, b = divmod(i % 775, 25)
    return w, j0, a, b


def read_pairs(lines, boundary=False):
    reserve, need = defaultdict(int), defaultdict(int)
    records = []
    for line in lines:
        i, d, left, right, take = map(int, line.split())
        require(min(i, d, left, right, take) > 0, "nonpositive certificate entry")
        l, r = i - d, i + d
        for x in (i, l, r):
            w = index(x)[0]
            if boundary:
                require(w == 0, "boundary index")
            else:
                require(1 <= w <= 22, "matrix index")
        require(
            all(a + b == 2 * c for a, b, c in zip(index(l), index(r), index(i))),
            "nonmatching monomials",
        )
        reserve[l] += left
        reserve[r] += right
        need[i] += take
        records.append((i, l, r, left, right, take))
    require(
        all(c == DEN for c in need.values())
        and all(c <= DEN for c in reserve.values())
        and not reserve.keys() & need.keys(),
        "invalid budget",
    )
    if not boundary:
        for i in STRONG:
            require(i not in need and reserve.get(i, 0) < DEN, "strict term exhausted")
    return records, need.keys(), reserve.keys()


def pair_checks(records, saved, sg):
    for i, l, r, left, right, take in records:
        x, y, z = saved[i], saved[l], saved[r]
        # Either x(T) is nonnegative or the two neighboring monomials
        # absorb the allocated portion by the arithmetic-geometric mean.
        b = [0] * (2 * len(x) - 1)
        K = 4 * left * right
        L = take * take
        for a, s in enumerate(x):
            for j0, t in enumerate(x):
                b[a + j0] += K * y[a] * z[j0] - L * s * t
        require(
            nonnegative(controls(sign(x, sg)), controls(sign(b, sg))),
            f"pair sign at {index(i)} with {index(l)}, {index(r)}",
        )


def interior(p, sg, proposals, progress=None):
    """Check all D columns of the positive powers of w."""
    mask = defaultdict(int)
    want = defaultdict(set)
    for s, (recs, targets, sources) in proposals.items():
        for i in targets:
            w, j0 = divmod(i // 775, NCOEF)
            mask[w, i % 775, s] |= FIRST << (WIDTH * j0)
        for i in set(targets) | set(sources) | set(STRONG):
            w, j0 = divmod(i // 775, NCOEF)
            want[w, i % 775].add(j0)
    saved = {}
    for w, x in columns(first_map(p, sg)):
        if not w:
            continue
        table = second_map(w, x)
        for code, q in enumerate(table):
            if not any(q):
                continue
            for j0 in want.get((w, code), ()):
                saved[(w * NCOEF + j0) * 775 + code] = [unpack(t, j0) for t in q]
            base = [a * b for a, b in zip(q, WEIGHT)]
            for s in (1, -1):
                rest = unresolved(sign(base, s), ALL ^ mask.get((w, code, s), 0), DEPTH)
                while rest:
                    hbit = rest & (-rest)
                    j0 = (hbit.bit_length() - 1) // WIDTH
                    pos = (w * NCOEF + j0) * 775 + code
                    require(
                        nonnegative(controls(sign([unpack(t, j0) for t in q], s))),
                        f"column sign at {index(pos)}, {s}",
                    )
                    rest -= hbit
        if progress:
            progress(w)
    for s, (recs, _, _) in proposals.items():
        for i in STRONG:
            require(nonnegative(controls(sign(saved[i], s)), strict=True), "strict term")
        pair_checks(recs, saved, s)


def boundary_table(p, sg):
    """The lower-dimensional check at h=j^2. Same maps at degree four."""
    require(
        sum(map(abs, p.values())) * 2**16 * 42**4 * 2**20 * 2**28 < FIRST, "boundary size"
    )
    a = (1 + BASE) ** 2 + BASE**2
    y = 2 * sg * BASE * (1 + BASE)
    # Homogenize s at degree four after substituting j. Powers of
    # the numerator and denominator are multiplied in ordinary u,k,t.
    f = defaultdict(int)
    for (w, j0, i, r, g), v in p.items():
        require(w == 0 and j0 <= 16 and i <= 8 and r <= 4 and g <= 4, "boundary degree")
        f[i, r, g] += v * (sg * BASE) ** j0 * (1 + BASE) ** (16 - j0)
    m = defaultdict(int)
    for (i, r, g), v in f.items():
        for x in range(5 - g):
            for z in range(g + 1):
                d = x + z
                h0 = 4 - g - x + z
                q = v * comb(4 - g, x) * comb(g, z) * (-1) ** x * a ** (4 - d) * y**d
                # (t+k)^h0 (1-kt)^(4-h0)
                for e in range(h0 + 1):
                    for l in range(5 - h0):
                        m[i + d, r + e + l, h0 - e + l] += (
                            q * comb(h0, e) * comb(4 - h0, l) * (-1) ** l
                        )
    for axis, n in ((0, 12), (1, 8)):
        y = defaultdict(int)
        for token, v in m.items():
            for l in range(n - token[axis] + 1):
                powers = list(token)
                powers[axis] += l
                y[tuple(powers)] += v * comb(n - token[axis], l)
        m = y
    out = defaultdict(int)
    for (i, r, t), v in m.items():
        value = v * BASE**i * (1 + BASE) ** (20 - i - r)
        for l in range(4, t - 1, -1):
            q = value * comb(4 - t, l - t)
            for z in range(l + 1):
                out[i + z, r + l - z, t] += q * comb(l, z)
            value *= 1 + BASE
    table = {}
    for (i, r, t), v in out.items():
        for j0 in range(49):
            q = unpack(v, j0)
            if q:
                table.setdefault(j0 * 775 + i * 25 + r, [0] * 5)[t] = q
    return table


def elevate(table):
    """Multiply by (1+D+U+K)^2 in the difficult boundary sector."""
    for _ in range(2):
        q = {}
        for i, v in table.items():
            for delta in (0, 775, 25, 1):
                a = q.setdefault(i + delta, [0] * 5)
                for j0, b in enumerate(v):
                    a[j0] += b
        table = q
    return table


def boundary(p, sg, proposals, c):
    table = boundary_table(p, sg)
    for s, (recs, need, _) in proposals.items():
        values = elevate(table) if (c, sg, s) == (1, -1, -1) else table
        for i, q in values.items():
            require(
                i in need or nonnegative(controls(sign(q, s))),
                f"boundary sign at {index(i)}, {s}",
            )
        pair_checks(recs, values, s)


def inertia(c, sg):
    """Check the leading minors at the rational base point in the text.

    At s=k=0 one has A=M_0 and B=M_2. Keep the fourth coordinate
    for the scalar Y entry in each list. No cleared denominators here.
    """
    x, z, h, j, T, u = (
        Fraction(16, 21),
        sg * Fraction(8, 21),
        Fraction(5, 16),
        sg * Fraction(1, 4),
        Fraction(11, 21),
        Fraction(1, 2),
    )
    L = 1 + h
    J = L + 4 * c * h
    Y = 4 * c * (3 + h) - 2 * L
    Q = 2 * (h - j * j) / L
    A = [1, x, 1 - 2 * j * j / L, T]
    B = [
        1 - Q,
        2 * x * J * j * j / (3 * L * L),
        1 - Q - 2 * T - 2 * j * j / L + 2 * Y * j * j * (h - j * j) / (3 * L**3),
        -T * (1 - 2 * J * (h - j * j) / (3 * L * L)),
    ]
    p = 1 / (1 + u * u)
    d = 1 - p
    D = [1, p * A[1] + d * B[1], 1, 1]
    e, f, g, r = [t - p * a - d * b for t, a, b in zip(D, A, B)]
    V = [d * (t - b) for t, b in zip(D, B)]
    a, b, c1, d1 = V
    y, l, w, v = [s + 2 * p * t for s, t in zip(V, D)]
    require(z == 2 * j / L and f == 0, "reference off diagonal")
    four = [[e, 0, -a, -b], [0, g, -b, -c1], [-a, -b, y, l], [-b, -c1, l, w]]
    five = [
        [e, 0, 0, -a, 0],
        [0, g, 0, -b, 0],
        [0, 0, r, 0, -d1],
        [-a, -b, 0, y, 0],
        [0, 0, -d1, 0, v],
    ]
    for matrix in (four, five):
        minor = Fraction(1)
        while matrix:
            pivot = matrix[0][0]
            minor *= pivot
            require(minor > Fraction(1, 100), "reference principal minor")
            matrix = [
                [v - x * w / pivot for v, w in zip(row, matrix[0][1:])]
                for x, *row in matrix[1:]
            ]


def proposals(c):
    # Each header consists of order, endpoint, sign of j, sign of T', count.
    out = {}
    lines = iter(
        Path(__file__).with_name("pairs.txt").read_text(encoding="ascii").splitlines()
    )
    total = 0
    for order in (0, 4, 5):
        for nu, sg, v in product((0, 1), (-1, 1), (-1, 1)):
            *head, n = map(int, next(lines).split())
            require(head == [order, nu, sg, v] and n >= 0, "record group")
            data = [next(lines) for _ in range(n)]
            total += n
            if nu == c:
                out.setdefault((order, sg), {})[v] = read_pairs(data, order == 0)
    require(total == 47291 and next(lines, None) is None, "record count")
    return out


def endpoint(task):
    c, part = task
    plans = proposals(c)
    for sg in (-1, 1):
        inertia(c, sg)
    if part in ("all", "face"):
        p = zerox(c)
        for sg in (-1, 1):
            boundary(p, sg, plans[0, sg], c)
        print("Verified h=j^2 at endpoint", c, flush=True)
    if part in ("all", "interior"):
        print("Expanding determinants at endpoint", c, flush=True)
        for order, p in zip((4, 5), matrices(c)):
            for sg in (-1, 1):

                def status(w, order=order, sg=sg):
                    if w % 5 == 0 or w == 22:
                        print(
                            "Endpoint", c, "order", order, "sign", sg, "power", w, flush=True
                        )

                interior(p, sg, plans[order, sg], status)
                print("Verified endpoint", c, "order", order, "sign", sg, flush=True)
    return c


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    parser.add_argument("--part", choices=("all", "face", "interior"), default="all")
    args = parser.parse_args()
    tasks = [(a, args.part) for a in (0, 1)]
    if args.jobs == 1:
        done = list(map(endpoint, tasks))
    else:
        with ProcessPoolExecutor(max_workers=2) as pool:
            done = list(pool.map(endpoint, tasks))
    require(done == [0, 1], "endpoint count")
    print("Commuting score checks passed for", args.part)
