"""Independent disk certificate.  Run with python3 -I -B independent.py.
Uses no code or data from the first certificate.  Integer coordinate x means x/R.
One-sided polynomial bounds, exact rational axis polynomials, a different log
series, trace+determinant, and endpoint interpolation with T'' bounded below.
"""

from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
memo = lru_cache(maxsize=None)
R = 1000 << 48
N = 80
d = Q(17, 100)
Lam = 1 + d * d + 2 * d / 3 * (1 + 2 / Q(19, 3))
A, B, C = d * d / Lam - Q(1, 500), -d / Lam, 1 / Lam - 1 - Q(1, 500)
S, cut, xlow, xhigh = R * 6 // 5, R * 119 // 100, R * 9 // 40, R * 39 // 40
lam = Q(11, 20)  # Hessian of the new radial minorant is lam I
assert lam * R % 1 == 0
lambda_R = int(lam * R)
assert 0 < A < Q(1, 40) and C < 0 and -Q(3, 20) < B < 0
assert (1 - lam - Q(1, 40) - Q(9, 25)) * (1 - lam) > Q(3, 20) ** 2
assert xlow + xhigh == S and xlow**2 + xhigh**2 > R**2


def ceil(n, m):
    return -((-n) // m)


def bounds(q):
    n, m = q.numerator * R, q.denominator
    return n // m, ceil(n, m)


Bl, Bu = bounds(B)
P2 = (360000, -210000)
L2 = (179616, -199168, 89838, -20286)


# a_i = quadratic coefficient - g'' plus signed polynomial d^2.
# Evaluate signed polynomial part (+ quadratic) exactly before rounding.
@memo
def algebra(x, axis, der):
    X = Q(x, R)
    out = (A, C)[axis] * (X * X / 2, X, 1)[der]
    for j, c in enumerate((P2, L2)[axis]):
        deg = 4 + 2 * j
        den = 1000000 * (deg * (deg - 1), deg - 1, 1)[der]
        out += Q((-1 if axis else 1) * c, den) * X ** (deg - der)
    return out


@memo
def diagonal(x, axis):
    return bounds(algebra(x, axis, 2) - Q(R**2, R**2 - x**2))[0]


# Coefficients by formal differentiation.
f = [Q(0)] + [Q(1, 2 * j * (2 * j - 1)) for j in range(1, N + 1)]


def derivative(p):
    return [j * p[j] for j in range(1, len(p))]


h = [2 * c for c in derivative(f)]
k = [2 * c for c in derivative(h)]


def coefs(p):
    return tuple(zip(*(bounds(c) for c in reversed(p))))


FC, HC, KC, KPC = map(coefs, (f, h, k, derivative(k)))


def down(poly, arg):
    assert arg >= 0
    y = 0
    for c in poly[0]:
        y = (c * R + y * arg) // R
    return y


def up(poly, arg):
    assert arg >= 0
    # Negate the coefficients to get the upper value.
    y = 0
    for c in poly[1]:
        y = (y * arg - c * R) // R
    return -y


@memo
def radial_lower(s):
    return down(HC, s), down(KC, s)


def curvature():
    # Bounding square covers both roots of x^2 + (cut - x)^2 = 1.
    # Split both directions together and use the sum/difference identity.
    L, U = R // 5, 99 * R // 100
    assert L + U == cut and L * L + U * U > R * R
    todo = [(L, U, L, U, 0)]
    seen = depth = passed = 0
    while todo:
        x, y, z, w, i = todo.pop()
        seen += 1
        depth = max(i, depth)
        if y + w < cut:
            continue
        l, m = max(x, cut - w), max(z, cut - y)
        gap = max(0, l - w, m - y)
        s = max(l * l + m * m, (cut * cut + gap * gap) // 2)
        if s > R * R:
            continue
        H, K = radial_lower(s // R)
        a, c = H + diagonal(y, 0), H + diagonal(w, 1)
        # All coordinates positive. Work at scale R^4 for the determinant.
        det = (a * c - Bl * Bl) * R**2 + K * (
            min(a * m * m, a * w * w) + min(c * l * l, c * y * y) - 2 * Bu * l * m
        )
        tr = (a + c) * R**2 + K * s
        if det >= 0 and tr >= 0:
            passed += 1
            continue
        assert i < 24, (x, y, z, w, i)
        for lo, hi in ((x, (x + y) // 2), ((x + y) // 2, y)):
            for bot, top in ((z, (z + w) // 2), ((z + w) // 2, w)):
                todo.append((lo, hi, bot, top, i + 1))
    return seen, passed, depth


# Instead of the atanh series, use log(t) = sum (1-1/t)^i/i.
# t in [1,2], so the omitted tail <= 1/(80*2^80) < 1/R.
@memo
def unit(t):
    assert R <= t <= 2 * R and R < 80 * 2**80
    l = u = 0
    b = t - R
    for j in range(80, 0, -1):
        l = ((l + R // j) * b) // t
        u = ceil((u + ceil(R, j)) * b, t)
    return l, u + 1


log2 = unit(2 * R)


@memo
def logarithm(t):
    assert t > 0
    k = 0
    while t < R:
        t *= 2
        k += 1
    l, u = unit(t)
    return l - k * log2[1], u - k * log2[0]


@memo
def axis_bounds(x, axis):
    assert 0 <= x <= R
    pl, pu = bounds(algebra(x, axis, 0))
    if x == R:
        return pl - log2[1], pu - log2[0], None, None
    a, b = logarithm(R + x)
    c, e = logarithm(R - x)
    # minus g and minus g' included here
    vl = pl - ceil((R + x) * b + (R - x) * e, 2 * R)
    vu = pu - ((R + x) * a + (R - x) * c) // (2 * R)
    dl, du = bounds(algebra(x, axis, 1))
    return vl, vu, dl + (c - b) // 2, du + ceil(e - a, 2)


@memo
def tangent(x):
    z = S - x
    _, ax, al, au = axis_bounds(x, 0)
    _, az, cl, cu = axis_bounds(z, 1)
    t = x * x + z * z
    F = up(FC, ceil(t, R))
    H, J = down(HC, t // R), up(HC, ceil(t, R))
    gl = al + (H * x + Bl * z) // R
    gu = au + ceil(J * x + Bu * z, R)
    hl = cl + (H * z + Bl * x) // R
    hu = cu + ceil(J * z + Bu * x, R)
    assert gl <= gu and hl <= hu
    intercept = F + ax + az + ceil(Bu * x * z - R * (x * gl + z * hl), R**2)
    return intercept, gl, gu, hl, hu


def plane_upper(p, u, v):
    a, b, c, e, f = p
    return a + ceil(max(b * u, c * u) + max(e * v, f * v), R)


@memo
def bridge(l, r):
    """Bound T'' from below by -(base + coeff1 |u-x| + coeff2 |v-z|).

    For e=(1,-1), y=x-z, p=(x,z), H=Hess J_N(p):
       T'' = ((a1',a2') + 2ky e + 2(k + k' y^2) p) . (q-p) - e.H.e .
    Here a_i<0, |a_i'| <= 2t(1+1/(1-t^2)^2), by direct differentiation
    with the absolute derivative of each polynomial curvature in t^2 <= 1.
    Use exact rationals after enclosing h,k,k' at the larger endpoint radius.
    """
    z = S - l
    s = ceil(max(l * l + z * z, r * r + (S - r) ** 2), R)
    m = Q(max(abs(2 * l - S), abs(2 * r - S)), R)
    H, K, Kp = (Q(up(p, s), R) for p in (HC, KC, KPC))
    base = 2 * H - 2 * B + K * m * m

    def coeff(t):
        b = Q(t, R)
        return 2 * b * (1 + 1 / (1 - b * b) ** 2 + K + Kp * m * m) + 2 * K * m

    # Multiply the three terms by chord width squared / 2 now.
    a = Q((r - l) ** 2, 2 * R**2)
    return tuple(bounds(a * b)[1] for b in (base, coeff(r), coeff(z)))


def dominates(u, v, target):
    vl = plane_upper(tangent(xlow), u, v)
    vr = plane_upper(tangent(xhigh), u, v)
    if max(vl, vr) > target:
        return False
    pieces = [(xlow, xhigh, vl, vr)]
    while pieces:
        l, r, vl, vr = pieces.pop()
        base, b, c = bridge(l, r)
        M = base + ceil(
            b * max(abs(u - l), abs(u - r)) + c * max(abs(v - S + l), abs(v - S + r)), R
        )
        # T <= (1-w)*vl + w*vr + M*w*(1-w), 0<=w<=1.
        # The maximum exceeds max(vl,vr) by max(0,M-|vl-vr|)^2/(4*M).
        assert M > 0
        if max(0, M - abs(vl - vr)) ** 2 <= 4 * M * (target - max(vl, vr)):
            continue
        mid = (l + r) // 2
        assert l < mid < r
        vm = plane_upper(tangent(mid), u, v)
        if vm > target:
            return False
        pieces.extend(((l, mid, vl, vm), (mid, r, vm, vr)))
    return True


def box_ok(a, b, c, d):
    x, z = (a + b) // 2, (c + d) // 2
    t = min(R, (x * x + z * z) // R)
    F, H, J = down(FC, t), down(HC, t), up(HC, t)
    assert R <= H <= J
    for u in (a, b):
        for v in (c, d):
            # Expand the radial minorant differently, grouping its h(t) factor.
            hfactor = 2 * (u * x + v * z) - x * x - z * z - t * R
            dist = (u - x) ** 2 + (v - z) ** 2
            y = F + axis_bounds(abs(u), 0)[0] + axis_bounds(abs(v), 1)[0]
            y += (
                min(H * hfactor, J * hfactor)
                + lambda_R * dist
                + 2 * min(Bl * u * v, Bu * u * v)
            ) // (2 * R**2)
            if not dominates(u, v, y):
                return False
    return True


def planes():
    seen = depth = passed = 0
    work = [(-R, R, -R, R, 0)]
    while work:
        a, b, c, d, i = work.pop()
        seen += 1
        depth = max(i, depth)
        if a + c > cut or max(a, -b, 0) ** 2 + max(c, -d, 0) ** 2 > R**2:
            continue
        if box_ok(a, b, c, d):
            passed += 1
            continue
        assert i < 23, (a, b, c, d, i)
        for x, y in ((a, (a + b) // 2), ((a + b) // 2, b)):
            for z, w in ((c, (c + d) // 2), ((c + d) // 2, d)):
                work.append((x, y, z, w, i + 1))
    return seen, passed, depth, bridge.cache_info().currsize


if __name__ == "__main__":
    a = curvature()
    assert a == (12733, 9478, 12)
    print("curvature (seen, certified, depth)", a, flush=True)
    b = planes()
    assert b == (4017, 2144, 11, 1169)
    print("planes (seen, certified, depth, intervals)", b, flush=True)
