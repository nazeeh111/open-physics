"""Orbit compression by averaging squared area polynomials with a concavity remainder."""

import gzip
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import factorial, isqrt, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "challengers"))
import second as s

if not __debug__:
    raise SystemExit("Enable assertions")

CASES = ("base", "sparse", "turned", "stripe", "dense", "align", "shift")

UNIT = 10**11
B = 10**24
keys = s.powers(4)


def patch(coeff, den):
    # Integer coefficients in units of B^{-1}, rounded down.
    z = (UNIT * den) ** 4
    return tuple(coeff[k] * B // z for k in keys)


@cache
def quadrature(order):
    # Integrate the barycentric Newton cardinal functions, then test
    # the resulting rational rule on the complete Cartesian monomial basis.
    d = 4 * order
    c = factorial(d) * factorial(d + 2)
    falling = [[1]]
    for i in range(d):
        p = falling[-1]
        falling.append([d * x - i * y for x, y in zip([0] + p, p + [0])])
    moments = [[(i, a * factorial(i)) for i, a in enumerate(poly) if a] for poly in falling]
    factors = [c // factorial(2 + i) for i in range(d + 1)]

    @cache
    def weight(a, b, e):
        num = sum(
            x * y * z * factors[i + j + k]
            for i, x in moments[a]
            for j, y in moments[b]
            for k, z in moments[e]
        )
        den = factorial(a) * factorial(b) * factorial(e)
        assert num % den == 0
        return num // den

    rows = [[weight(*sorted((i, j, d - i - j))) for j in range(d + 1 - i)] for i in range(d + 1)]
    for h, k in s.powers(d):
        val = sum(w * i**h * j**k for i, row in enumerate(rows) for j, w in enumerate(row))
        assert val * factorial(h + k + 2) == c * d ** (h + k) * factorial(h) * factorial(k)
    return rows, c


def longer_integral(poly, divisor, rho):
    # Nine Taylor terms after the constant. The total polynomial degree
    # is at most 36. Nodes and weights are never used on a square root.
    order = 9
    d = 4 * order
    rows, c = quadrature(order)
    h = divisor * d**4
    b = [F(1)]
    for i in range(order + 1):
        b.append(b[-1] * F(1 - 2 * i, 2 * (i + 1)))
    e = lcm(*(t.denominator for t in b[:-1]))
    coeff = [int(t * e) * h ** (order - i) for i, t in enumerate(b[:-1])]
    total = 0
    for i, row in enumerate(rows):
        v0, v1, v2, v3, v4 = [
            sum(poly[l, m] * i**l * d ** (4 - l - m) for l in range(5 - m)) for m in range(5)
        ]
        for j, w in enumerate(row):
            value = (((v4 * j + v3) * j + v2) * j + v1) * j + v0
            y = 0
            for t in reversed(coeff):
                y = y * value + t
            total += w * y
    return F(total, c * e * h**order), abs(b[-1]) * rho ** (order + 1) / (2 * (1 - rho))


def evaluate_group(group, refine):
    n = len(group)
    mean = tuple(sum(t) // n for t in zip(*group))
    spread = max(sum(abs(x - y) for x, y in zip(row, mean)) for row in group) + 15
    P = dict(zip(keys, mean))
    bounds = s.bernstein24(P)
    low, high = min(bounds), max(bounds)
    a = isqrt((low + high) // 48)
    assert a > 0
    h = 24 * a * a
    rho = F(max(abs(low - h), abs(high - h)), h)
    assert rho < F(1, 8)
    P[0, 0] -= a * a
    if refine:
        val, rem = longer_integral(P, a * a, rho)
    else:
        val = s.integrate(P, a * a)
        rem = 33 * rho**7 / (4096 * (1 - rho))
    # sqrt of the mean on the parameter triangle
    lower = F(a, 10**12) * (val - rem)
    upper = F(a, 10**12) * (val + rem)
    # Uniform floor on squared lengths, and remainder from within-group spread.
    m = isqrt(low // 24 - spread)
    assert m > 0
    # All actual polynomial values >= mean - spread/B.
    # The averaged difference from the mean is nonnegative and <=30/B.
    err = F(spread**2, 16 * 10**12 * m**3)
    shift = F(30, 4 * 10**12 * m)
    return n * (lower - err), n * (upper + shift), rho


def verify(path):
    doc = json.loads(gzip.decompress(path.read_bytes()))

    D, M, A, V, E, shapes = s.mesh(doc)
    n = len(A)
    degree = list(map(len, A))
    pairs = Counter(tuple(sorted((degree[i], degree[j]))) + (len(G),) for i, j, x, y, G in M)
    print(path.name, "cells", n, "oriented cell maps", len(shapes), flush=True)
    initial, gradient, corr = s.transfers(D, M, A)
    volumes = [0] * n

    groups = defaultdict(list)
    for k, (i, j, x, y, G) in enumerate(M):
        delta = corr[k]
        den = max(t.denominator for t in delta)
        left = right = 0
        for p in G:
            Y = s.displace(p, delta, den)
            J = s.jacobian(Y)
            left += s.cone(Y, J, s.times(x, den), 1)
            right += s.cone(Y, J, s.times(y, den), -1)
            coeff = s.products((v, v, 1) for v in J)
            row = patch(coeff, den)
            # Grouping comparable polynomials only reduces the amount of
            # arithmetic. No equality of shapes or of metrics is assumed.
            key = tuple((r + 5 * 10**16) // 10**17 for r in row)
            groups[tuple(sorted((degree[i], degree[j]))), key].append(row)
        l = F(left, den**3)
        r = F(right, den**3)
        assert (l, r) == (
            initial[k][0] + 18 * s.dot(delta, gradient[k]),
            initial[k][1] - 18 * s.dot(delta, gradient[k]),
        )
        volumes[i] += l
        volumes[j] += r
    assert all(n * v == 2160 * D for v in volumes)
    assert sum(map(len, groups.values())) == 3 * E
    lo = hi = 0
    worst = F()
    types = defaultdict(lambda: [0, 0])
    Q = 10**17
    for (classes, _), group in groups.items():
        l, h, rho = evaluate_group(group, n >= 388)
        worst = max(rho, worst)
        assert l > 0 and h >= l
        u = l * Q // 1
        v = -(-h * Q // 1)
        lo += u
        hi += v
        for z in classes:
            types[z][0] += u
            types[z][1] += v
    assert sum(v[0] for v in types.values()) == 2 * lo
    assert sum(v[1] for v in types.values()) == 2 * hi

    def scale(value, divisor):
        # Unit volume scale ((n U^3)/D)^(2/3).
        a = (value * 10**15) ** 3 * (n * UNIT**3) ** 2
        b = (Q * divisor) ** 3 * D**2
        x, y = 0, 2**76
        while y - x > 1:
            k = (x + y) // 2
            if k**3 * b <= a:
                x = k
            else:
                y = k
        assert x**3 * b <= a < (x + 1) ** 3 * b
        return x

    def bounds(lo, hi, divisor=1):
        return [scale(lo, divisor), scale(hi, divisor) + 1]

    row = dict(
        name=path.name,
        cells=n,
        vertices=V,
        edges=E,
        faces=len(M),
        patches=3 * E,
        groups=len(groups),
        maps=len(shapes),
        order=9 if n >= 388 else 6,
        types=Counter(degree),
        pairs={"-".join(map(str, k)): v for k, v in sorted(pairs.items())},
        area=bounds(2 * lo, 2 * hi, n),
        by_type={k: bounds(*v) for k, v in types.items()},
        radius=worst * 10**6 // 1 + 1,
    )
    print("result", json.dumps(row, sort_keys=True), flush=True)

    return row, shapes


def main():
    for name in sys.argv[1:] or CASES:
        a, h = verify(HERE / (name + ".json.gz"))
        assert a["area"][0] > 528833 * 10**10


if __name__ == "__main__":
    main()
