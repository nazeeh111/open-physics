"""Exact finite challenges for the all-allocation, one-bit observation model.

Use Python 3.12 with only the standard library. The script checks the
differentiated constraints at the initial point. It does not integrate the flow.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod

counts = Counter()


def test(value, name):
    if not value:
        raise ArithmeticError(name)
    counts[name] += 1


def modular_rank(rows, p=1009):
    """One nonzero minor over this prime gives an exact lower bound over Q."""
    mat = [list(row) for row in rows]
    pivot = 0
    for col in range(len(mat[0])):
        source = next((j for j in range(pivot, len(mat)) if mat[j][col] % p), None)
        if source is None:
            continue
        mat[source], mat[pivot] = mat[pivot], mat[source]
        inverse = pow(mat[pivot][col], -1, p)
        for j in range(pivot + 1, len(mat)):
            if mat[j][col] % p:
                scale = mat[j][col] * inverse % p
                mat[j] = [(a - scale * b) % p for a, b in zip(mat[j], mat[pivot], strict=True)]
        pivot += 1
    return pivot


def design(k):
    """Return the baseline and the 2k replacement pairs used in the proof.

    The baseline (1, 0) codes the unaltered allocation. In a replacement
    (a, b), combine a positive-endpoint rows and b negative-endpoint rows.
    Fill the remaining slots from this group with a+b-1 copies of (0, 0).
    """
    if type(k) is not int or k < 6 or k % 2:
        raise ValueError("k must be even and at least six")
    m = k // 2
    result = [(1, 0)]
    for degree in range(2, k + 1):
        i = max(0, degree - m)
        pairs = [(j, degree - j) for j in range(i, min(degree, m) + 1)]
        result.extend(pairs if degree <= 3 else pairs[:2])
    return result


def replacement(k):
    m = k // 2
    rows = list(product(range(m + 1), repeat=2))
    tests = []
    reduced = []
    menu = design(k)
    for a, b in rows:
        if a + b == 0:
            continue
        table = Counter({(1, 0): m - a, (0, 1): m - b, (0, 0): a + b - 1})
        table[a, b] += 1
        tests.append(tuple(table[t] for t in rows))
        if (a, b) in menu:
            reduced.append(tests[-1])
        test(
            sum(tests[-1]) == k
            and sum(x * table[x, y] for x, y in rows) == m
            and sum(y * table[x, y] for x, y in rows) == m,
            "replacement feasibility",
        )
    test(modular_rank(tests) == len(rows) - 2, "two-dimensional scaling ambiguity")

    test(
        len(menu) == len(reduced) == 2 * k + 1 and len(set(reduced)) == len(menu),
        "design size and distinct queries",
    )
    needed = {(a, b) for a, b in rows if 2 <= a + b <= 3}
    test(needed.issubset(menu), "scaled conic tests available")
    samples = [
        [(z - 1) ** (2 * a) * (z + 1) ** (2 * b) for z in range(2 * k + 1)] for a, b in rows
    ]
    test(modular_rank(samples) == 2 * k, "span checked by finite values")
    used = set(menu) | {(0, 0), (0, 1)}
    test(
        modular_rank([samples[rows.index(t)] for t in used]) == 2 * k,
        "same span from reduced menu",
    )
    for a, b in rows:
        test((a + b) * 2 < 2 * k - 1 or a == b, "absent next-highest power")
    return rows


def conic():
    # Test both signs in D = ±2 and off the conic.
    scales = [F(1, 3), F(1), F(2), F(3), F(5)]
    for a, b, z in product(scales, scales, [F(3, 2), F(2), F(5), F(13)]):
        if b < 1:
            continue
        u, v = a * a * (z - 1) ** 2, b * b * (z + 1) ** 2
        D, L = b * (z + 1) - a * (z - 1), b * (z + 1) + a * (z - 1)
        G = (v - u) ** 2 - 8 * (u + v) + 16
        x, y = u / (a * a), v / (b * b)
        J = (b - a) ** 2 * ((x + y) / 2 - 1) + (b * b - a * a) * (y - x) / 2 + (a + b) ** 2 - 4
        test(L > 2 and G * J == (D * D - 4) ** 2 * (L * L - 4), "scaled conic identity")
        if D == -2:
            test(v < u, "wrong branch excluded by linear sign")


def basis(nodes, t):
    """Interpolate on positive nodes with a zero derivative at zero."""
    out = []
    for i, x in enumerate(nodes):
        other = nodes[:i] + nodes[i + 1 :]
        b = 1 / sum(1 / y for y in other)
        out.append((t + b) / (x + b) * prod((t - y) / (x - y) for y in other))
    return out


def interpolation(r):
    nodes = [F(3 * j + 1, 4 * r) for j in range(1, r)]
    b = 1 / sum(1 / x for x in nodes)
    for t in (F(0), F(1, 2 * r), F(1, 2), nodes[2], F(1)):
        L = basis(nodes, t)
        Q = (t + b) * prod(t - x for x in nodes)
        for j in (0, *range(2, r + 5)):
            residual = t**j - sum(a * x**j for a, x in zip(L, nodes, strict=True))
            test(abs(residual) <= abs(Q) * comb(j, r), "missing-power interpolation bound")
            if j == r:
                test(residual == Q, "sharp sign and constant on degree r")


def tangent(k, q, rows):
    """Positive rational clustered spectra. Exact linearized constraints."""
    n, r = 2 * q - 1, 2 * k
    ell = n + 2 - r
    xi = F(k - 1, k)
    y = (1 - xi) / r
    # Fixed spacing constant permits moderate degrees in this local test.
    z = y / (4 * n)
    cluster = [y + z * (r + 1 - 2 * i - F(1, r)) for i in range(1, r + 1)]
    masses = [xi, *cluster, z]
    test(
        sum(masses) == 1 and list(reversed(sorted(masses))) == masses and masses[-1] > 0,
        "rank-r+2 spectrum",
    )
    ts = masses[:r]
    v = masses[r]
    a = [c * (v / x) ** (ell - 1) for c, x in zip(basis(ts, v), ts, strict=True)]
    b = [c * (z / x) ** (ell - 1) for c, x in zip(basis(ts, z), ts, strict=True)]
    dz = (sum(a) - 1) / (1 - sum(b))
    velocities = [-aa - bb * dz for aa, bb in zip(a, b, strict=True)] + [F(1), dz]
    test(sum(velocities) == 0, "trace stationary")
    pairs = list(zip(masses, velocities, strict=True))

    for j in range(r + 1):
        differential = sum(t ** (ell + j - 1) * w for t, w in pairs)
        test((differential == 0) == (j != 1), "exact powers stationary except omitted one")
    for a, b in rows:
        exponent = n + 2 - 2 * a - 2 * b

        def derivative(t, a=a, b=b, exponent=exponent):
            return (
                t**exponent
                * (1 - t) ** (2 * a)
                * (1 + t) ** (2 * b)
                * (exponent / t - 2 * a / (1 - t) + 2 * b / (1 + t))
            )

        test(sum(derivative(t) * w for t, w in pairs) == 0, "all slot marginals stationary")
    terms = [
        w * t ** (n * k - 1) * (1 - t * t) ** (k - 1) * (n - (n + 2) * t * t) for t, w in pairs
    ]
    test(
        abs(terms[0]) > sum(abs(v) for v in terms[1:]),
        "leading atom controls nonzero target differential",
    )


def closure_pair(k, q, rows):
    """Bound every normalized success against the limiting common value."""
    n = 2 * q - 1
    W = (F(1, 2) ** (n - 1) * F(3, 4)) ** k

    def atom(t):
        return (t**n * (1 - t * t)) ** k

    lo, hi = F(1, 2), F(3, 4)
    test(atom(lo) < W < atom(hi), "single-point root bracket")
    for _ in range(92):
        mid = (lo + hi) / 2
        if atom(mid) < W:
            lo = mid
        else:
            hi = mid
    Z = 256
    tiny = (1 - lo) / Z
    correction = max(
        Z
        * (tiny / lo) ** (n + 2 - 2 * a - 2 * b)
        * ((1 - tiny) / (1 - lo)) ** (2 * a)
        * ((1 + tiny) / (1 + lo)) ** (2 * b)
        for a, b in rows
    )
    ratio = atom(lo) / W
    eps = F(1, 10**16)
    test(
        1 - eps < ratio and ratio * (1 + correction) ** k < 1 + eps,
        "uniform success bracket over all tables",
    )

    gap = (atom(lo) + Z * atom(tiny) - 2 * atom(F(1, 2))) / W
    test(
        abs(gap - (1 - F(2) ** (1 - k))) < eps, "target gap near limiting single-support value"
    )
    base = F(k - 1, k) ** (k - 1) / (2 * k * k)
    test((base > F(2) ** (-k)) == (k >= 10), "dominant exponential term")


def observation_metric():
    # Pythagorean parameterization of (sqrt(success),sqrt(failure)).
    support = [
        (2 * t / (1 + t * t), (1 - t * t) / (1 + t * t)) for t in (F(j, 100) for j in range(42))
    ]
    for (s, u), (t, v) in product(support, repeat=2):
        affinity = s * t + u * v
        test(
            2 * s * s <= 1
            and F(1, 2) <= affinity <= 1
            and (s - t) ** 2 <= 2 * (1 - affinity) <= 2 * (s - t) ** 2,
            "Bernoulli square-root distance comparison",
        )


def main():
    conic()
    for k in (6, 8, 10, 12):
        rows = replacement(k)
        interpolation(2 * k)
        for q in (k + 4, 2 * k + 3, 4 * k + 1):
            tangent(k, q, rows)
        closure_pair(k, 2 * k + 3, rows)
    observation_metric()
    for name, n in sorted(counts.items()):
        print(n, name)


if __name__ == "__main__":
    main()
