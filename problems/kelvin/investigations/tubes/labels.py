"""Exact geometry and loss estimates for the bounded label fields.

Run with Python 3.11+ and assertions enabled. The accompanying proof uses
the fixed-trace flux and edge imbalance from investigations/refinement.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import isqrt, lcm
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "proofs"))
import curved as c

SCALE = 10**10
SHIFT = F(-2241748043000649842315946112171, 4157550941451477476747942559810000000000000)
W = 240


def root(x, q):
    """Round sqrt(x)/q upwards, without a floating-point operation."""
    return F(isqrt(x * SCALE**2 // q**2) + 1, SCALE)


def up(x, scale=10**6):
    return -(-x * scale // 1)


def norm_bound(vectors, q):
    return root(max(c.dot(v, v) for v in vectors), q)


@cache
def mon(d):
    # Homogeneous power coefficients of the constant 1 in degree d.
    return {c.idx(k): c.multi(k) for k in c.exps(d)}


def ratio(vector, degree, determinant, q):
    # Elevate the numerator to the same degree as the positive denominator.
    high = [c.prod(t, mon(16 - degree)) for t in vector]
    return max(root(sum(A.get(j, 0) ** 2 for A in high) * q**2, determinant[j]) for j in mon(16))


def poly(values):
    return [{c.idx(k): c.multi(k) * v[i] for k, v in values.items()} for i in range(3)]


def cross(U, V):
    return [
        c.combine([(1, c.prod(U[i], V[j])), (-1, c.prod(U[j], V[i]))])
        for i, j in ((1, 2), (2, 0), (0, 1))
    ]


def upper_norm(P, degree, q):
    return max(root(sum(T.get(j, 0) ** 2 for T in P), m * q) for j, m in mon(degree).items())


def grade(t):
    # Positions of the three vertices of a subtriangle in the new
    # coordinates (u,v), multiplied by W. The surface itself is unchanged.
    assert all(z % 6 == 0 for z in t)
    _, a, b = (z // 6 for z in t)
    if a == 6:
        return W, 0
    if b == 6:
        return 0, W
    if max(a, b) <= 3:
        return 40 * a, 40 * b
    k = 6 if max(a, b) == 5 else 20
    return (W - k * (6 - a), k * b) if a > b else (k * a, W - k * (6 - b))


def patch(X, q, normal, coords):
    # All vectors are integer numerators. In graded coordinates the
    # common coordinate denominator is Q = q times the affine determinant.
    p = 6
    points = dict(zip(c.exps(p), X, strict=True))
    (x0, y0), (x1, y1), (x2, y2) = coords
    f, g, h, k = x1 - x0, y1 - y0, x2 - x0, y2 - y0
    det = f * k - g * h
    assert det > 0
    U, V = {}, {}
    for t in c.exps(p - 1):
        a, b, d = t
        L = c.sub(points[a, b + 1, d], points[a + 1, b, d])
        R = c.sub(points[a, b, d + 1], points[a + 1, b, d])
        U[t] = tuple(W * p * (k * s - g * w) for s, w in zip(L, R))
        V[t] = tuple(W * p * (f * w - h * s) for s, w in zip(L, R))
    Q = q * det
    P = {t: tuple(z * det for z in y) for t, y in points.items()}
    J = cross(poly(U), poly(V))
    slope = max(norm_bound(U.values(), Q), norm_bound(V.values(), Q))
    area = upper_norm(J, 10, Q**2)

    # Degree-six Bernstein controls for D = X - u X_u - v X_v.
    D = {}
    for t, y in P.items():
        v = [p * W * j for j in y]
        for a, z in enumerate(t):
            if not z:
                continue
            index = tuple(u - int(l == a) for l, u in enumerate(t))
            for j in range(3):
                v[j] -= z * (coords[a][0] * U[index][j] + coords[a][1] * V[index][j])
        assert all(u % (p * W) == 0 for u in v)
        D[t] = tuple(u // (p * W) for u in v)

    for side in (0, 1):
        offset = tuple(z * Q // 2 * side for z in normal)
        PD = poly({k: c.sub(v, offset) for k, v in D.items()})
        Z = {k: c.sub(v, offset) for k, v in P.items()}
        determinant = {j: (1 - 2 * side) * w for j, w in c.pair(poly(Z), J).items()}
        assert determinant.keys() == mon(16).keys() and min(determinant.values()) > 0
        volume = (c.integrate(16, determinant) * det) / (3 * Q**3 * W**2)
        bounds = dict(S=area, X=norm_bound(Z.values(), Q), R=slope, q2=ratio(J, 10, determinant, Q))
        for order, sign in [(3, -1), (4, 1)]:
            E = {k: tuple(u + sign * v for u, v in zip(V[k], U[k])) for k in U}
            numerator = cross(poly(E), PD)
            bounds[f"C{order}"] = upper_norm(numerator, 11, Q**2)
            bounds[f"q{order}"] = ratio(numerator, 11, determinant, Q)
        yield side, volume, bounds


def counts():
    path = ROOT / "investigations/refinement/graded66.json"
    p, n, q, entries = c.build(path)
    assert (p, n, q) == (6, 6, 10**13)
    totals = defaultdict(F)
    maxima = defaultdict(F)
    volumes = [F(), F()]
    for tag, m, Y in entries:
        assert c.reverse(tag)[0] in c.O[2:]
        key = (34, 1, 1)
        for part in c.split(p, n):
            shift = SHIFT if tag[0] in c.O[:2] and key in part else F()
            Q = lcm(q, shift.denominator)
            X = [
                tuple(
                    u * (Q // q) + (v * int(shift * Q) if k == key else 0)
                    for u, v in zip(Y[k], tag[1])
                )
                for k in part
            ]
            coords = [grade(part[i]) for i in (0, -1, p)]
            assert all(u >= 0 and v >= 0 and u + v <= W for u, v in coords)
            # Every nonzero layer height is at least 1/W.
            end = any(abs(u - v) == W for u, v in coords)
            outer = [u for u, v in coords if u + v == W]
            assert len(outer) <= 2
            if len(outer) == 2:
                cat = "U"
                width = F(max(outer) - min(outer), W)
            if len(outer) == 1:
                cat = "V"
                slopes = [F(u - outer[0], W - u - v) for u, v in coords if u + v < W]
                width = max(slopes) - min(slopes)
            for side, vol, T in patch(X, Q, tag[1], coords):
                volumes[int(side or tag[0] in c.O[2:])] += m * vol
                for k, z in T.items():
                    maxima[k] = max(maxima[k], z)
                if outer:
                    if not side:
                        totals[cat + "S"] += m * width * T["S"]
                    totals[cat + "C"] += m * width * T["C3"]
                    totals[cat + "W"] += m * width * T["S"] * T["X"]
                if end:
                    if not side:
                        totals["PS"] += m * T["S"]
                    totals["PC"] += m * T["C4"]
    assert volumes == [2, 6]
    print("reintegrated volumes", *volumes)
    print("maxima x 10^6 rounded up", {k: up(v) for k, v in sorted(maxima.items())})
    print("weighted sums x 10^6 rounded up", {k: up(v) for k, v in sorted(totals.items())})
    assert maxima["X"] <= F(725, 1000) and maxima["R"] <= F(522, 1000)
    assert maxima["q2"] <= F(201, 100) and maxima["q3"] <= F(39, 10) and maxima["q4"] <= F(63, 10)
    caps = dict(US=43, VS=362, PS=91, UC=148, VC=1240, PC=430, UW=59, VW=498)
    assert caps.keys() == totals.keys() and all(totals[k] <= caps[k] for k in caps)


def endpoint(radius, exceptions, b):
    # External rational inputs from dual.txt and junctions.txt.
    base = F(5288338907786260, 10**15)
    p = F(167, 1000)
    eta = F(702, 100000)
    d = F(467, 100000)
    assert F(7017136, 10**9) <= eta and 2 * eta / (3 + eta) <= d
    H = F(201, 100) * radius
    a = F(63, 10) * radius
    assert H <= a < b < F(1, W) and F(725, 1000) * b <= F(1, 10000)
    face = d * b * (43 + 181 * b) + 91 * b**2 / 4
    change = d * H * (148 + 1240 * b) + 215 * H * b + p * H * b * (59 + 249 * b)
    price = (F(201, 100) + F(3, 2) * F(39, 10) + F(63, 10)) / (b - a)
    value = base - (face + change) / 4 - 2 * (price + 2 * p) * exceptions
    print(
        "radius",
        radius,
        "exception fraction",
        exceptions,
        "b",
        b,
        "mean full area lower bound x 10^12",
        value * 10**12 // 1,
    )
    assert value > F(528833, 100000)
    return value


def final_tests():
    assert endpoint(F(1, 10**5), 0, F(64, 10**6)) > F(5288332, 10**6)
    assert endpoint(0, F(1, 10**11), F(74, 10**6)) > F(5288331, 10**6)
    assert endpoint(F(1, 10**5), F(1, 2 * 10**12), F(79, 10**6)) > F(52883304, 10**7)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    counts()
    final_tests()
