#!/usr/bin/env python3
"""Exact reconstruction of the block-diagonal price calculations.

Run with Python 3.10+ and no dependencies. All computations use integers or
fractions. The threshold check uses global polynomial signs, independently
of the stationary point and the bisection procedure in the article.
"""

from fractions import Fraction as Q
from itertools import pairwise
from math import comb, gcd

ZERO = Q(0)
ONE = Q(1)
THIRD = Q(1, 3)
BASE = Q("5.197042499290087")
TOP = BASE + Q(1, 10**15)
UNIT = Q(1, 10**10)


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def cubic(s):
    return ((s - 2) * s - 17) * s + 2


def lam(s):
    return 4 / (Q(s) - 1)


def grid_root(sign_fn, lo, hi, digits):
    """Enclose a unique crossing from negative to positive on a decimal grid."""
    scale = 10**digits
    low, high = int(lo * scale), int(hi * scale)
    require((low, high) == (lo * scale, hi * scale), "exact grid endpoints")
    require(sign_fn(Q(low, scale)) < 0 < sign_fn(Q(high, scale)), "root range")
    while high - low > 1:
        mid = (low + high) // 2
        side = sign_fn(Q(mid, scale))
        require(side != 0, "strict decimal bracket")
        if side > 0:
            high = mid
        else:
            low = mid
    return Q(low, scale), Q(high, scale)


def decimal(x, digits=15):
    """Exact conversion of a nonnegative decimal grid point."""
    i = x * 10**digits
    require(i.denominator == 1 and i >= 0, "decimal grid")
    return (
        str(i.numerator // (10**digits))
        + "."
        + str(i.numerator % 10**digits).zfill(digits)
    )


def bracket(label, span, digits=15):
    print(
        "  "
        + decimal(span[0], digits)
        + " < "
        + label
        + " < "
        + decimal(span[1], digits)
    )


# Polynomial coefficients are listed in order of increasing degree.
D = (ONE, ZERO, Q(3))
V = (Q(3, 4), Q(3, 2), Q(3, 4))


def add(a, b):
    out = [ZERO] * max(len(a), len(b))
    for v in (a, b):
        for i, x in enumerate(v):
            out[i] += x
    return tuple(out)


def mul(a, b):
    out = [ZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return tuple(out)


def scale(x, a):
    return tuple(x * v for v in a)


def deriv(a):
    return tuple(i * a[i] for i in range(1, len(a)))


def value(a, z):
    out = ZERO
    for x in reversed(a):
        out = x + z * out
    return out


def numerator(p, l):
    # g = (1-3z^2)/D. Thus c = 1-(1-g)/p = U/D, cos^2 m = V/D.
    u = add(D, (ZERO, ZERO, -6 / Q(p)))
    return add(mul(u, u), scale(l, mul(V, add(D, u))))


def quartic(p, s, shift=ZERO):
    # Same sign as 2 f_p(s,z) - s - shift, pointwise.
    return add(scale(2, numerator(p, lam(s))), scale(-s - shift, mul(D, D)))


def bernstein(a):
    # z = t/3. Express t^j in degree n on [0,1].
    n = len(a) - 1
    b = tuple(
        sum(a[j] * comb(i, j) / (3**j * comb(n, j)) for j in range(i + 1))
        for i in range(n + 1)
    )
    # Positive common rescaling permits exact integer-only subdivision.
    d = 1
    for x in b:
        d *= x.denominator // gcd(d, x.denominator)
    return tuple(x.numerator * (d // x.denominator) for x in b)


def split(b):
    left, right = [], []
    while b:
        # The j-th row contains 2^j times the midpoint averages.
        # Scale each captured coefficient to the same factor 2^n.
        left.append(b[0] << (len(b) - 1))
        right.append(b[-1] << (len(b) - 1))
        b = tuple(x + y for x, y in pairwise(b))
    return tuple(left), tuple(reversed(right))


def sign_max(a, log=False):
    """Prove max positive by a rational point, or negative by full coverage."""
    nodes = [(bernstein(a), ZERO, THIRD, 0)]
    leaves = 0
    coverage = ZERO
    while nodes:
        b, l, r, depth = nodes.pop()
        if max(b) < 0:
            coverage += r - l
            leaves += 1
            continue
        if b[0] > 0 or b[-1] > 0:
            point = l if b[0] > 0 else r
            require(value(a, point) > 0, "direct witness")
            if log:
                print("positive at z = " + str(point))
            return 1
        require(depth < 120, "unresolved polynomial sign")
        left, right = split(b)
        mid = (l + r) / 2
        nodes.extend([(right, mid, r, depth + 1), (left, l, mid, depth + 1)])
    require(leaves > 0 and coverage == THIRD, "strict negative certificate")
    if log:
        print("negative on all " + str(leaves) + " subintervals")
    return -1


def certify_pair(label, positive, negative):
    print(" ", label)
    print("    ", end="")
    require(sign_max(positive, True) > 0, label)
    print("    ", end="")
    require(sign_max(negative, True) < 0, label)


def thresholds():
    require(cubic(BASE) < 0 < cubic(TOP), "printed cubic bracket")
    require(3 * 5**2 - 4 * 6 - 17 > 0, "increasing cubic")
    require(Q(".952") < lam(TOP) < lam(BASE) < Q(".954"), "lambda")
    require(
        Q(".5748151562") < (BASE + 4) / 16 < (TOP + 4) / 16 < Q(".5748151563"), "score"
    )
    print("Cubic signs at the two published endpoints:", cubic(BASE), cubic(TOP))
    low, high = grid_root(cubic, 5, 6, 24)
    bracket("s_*", (low, high), 24)
    print("Published decimal tests by quartic sign")
    p0 = Q("1.9352894097")
    certify_pair("p_*", quartic(p0 + UNIT, TOP), quartic(p0, BASE))
    require(sign_max(quartic(1, BASE)) < 0, "strict feasibility at p=1")
    print("  2F_1(s_*) < s_*")
    w0 = ("0.5701673357", "0.5750775478", "0.5784521609", "0.5808998152")
    q0 = ("0", "0.0075634324", "0.0528657379", "0.0592508770")
    for k in range(1, 5):
        w, q = Q(w0[k - 1]), Q(q0[k - 1])
        s = 16 * w - 4
        certify_pair(f"w(sigma({k}))", quartic(k, s), quartic(k, s + 16 * UNIT))
        if k > 1:
            require(0 < q < q + UNIT < Q(3, 50), "correction cap")
            certify_pair(
                f"q_{k}",
                quartic(k, TOP, (k - 1) * q),
                quartic(k, BASE, (k - 1) * (q + UNIT)),
            )
    require(Q(w0[1]) > Q(".574891572"), "comparison to quoted upper bound")
    print("Independent tighter decimal intervals")

    def corrected_root(fn):
        left = grid_root(lambda x: fn(x, low), 0, 4, 15)
        right = grid_root(lambda x: fn(x, high), 0, 4, 15)
        return min(left[0], right[0]), max(left[1], right[1])

    # The p root increases in s.
    p_lo = grid_root(lambda p: sign_max(quartic(p, low)), 1, 4, 15)[0]
    p_hi = grid_root(lambda p: sign_max(quartic(p, high)), 1, 4, 15)[1]
    bracket("p_*", (p_lo, p_hi))
    for k in range(1, 5):
        ww = grid_root(
            lambda w, k=k: -sign_max(quartic(k, 16 * w - 4)), Q(9, 16), Q(10, 16), 15
        )
        bracket(f"w(sigma({k}))", ww)
        if k > 1:
            qq = corrected_root(lambda q, s, k=k: -sign_max(quartic(k, s, (k - 1) * q)))
            bracket(f"q_{k}", qq)
    return low, high


def stationary(p, l):
    # Differentiate N/D^2 using the numerator built from the two factors.
    n = numerator(p, l)
    h = add(mul(deriv(n), D), scale(-2, mul(n, deriv(D))))
    require(h[-1] == 0, "degree-five cancellation")
    return h[:-1]


def calculus():
    print("Polynomial identities and slope")
    # Both sides are degree <= 2 in 1/p and degree <= 1 in lambda.
    # The 3 by 2 grid therefore proves a polynomial identity throughout.
    for p in map(Q, (1, 2, 4)):
        b = 3 - 6 / p
        for l in (ZERO, ONE):
            h = stationary(p, l)
            printed = (
                3 * l,
                -(24 / p + (6 + 9 / p) * l),
                -27 * l / p,
                -(24 * b / p + 3 * l * (9 + b) / 2),
                -9 * l * (3 + b) / 2,
            )
            require(h == printed, "H coefficients")
            # H = -12 z (2U + lambda V)/p + lambda (D+U)V1
            # V1 = (3/2)(1+z)(1-3z).
            u = (ONE, ZERO, b)
            v1 = (Q(3, 2), -Q(3), -Q(9, 2))
            factored = add(
                mul((ZERO, -12 / p), add(scale(2, u), scale(l, V))),
                scale(l, mul(add(D, u), v1)),
            )
            require(h == factored, "stationarity identity")
    # At lambda=0 the derivative in z is -24(1+3 b z^2)/p <= 0
    # since b >= -3. The coefficient of lambda in H' is affine in 1/p.
    for p in (1, 4):
        dz = deriv(add(stationary(p, ONE), scale(-1, stationary(p, ZERO))))
        require(max(dz) <= 0 and dz[0] < 0, "strict decrease of H")
    print("  H and its stationary equation agree identically. H decreases strictly.")
    z = Q(9, 50)
    l0, l1 = Q(952, 1000), Q(954, 1000)
    lead = 3 - 6 * z - 18 * z**3 - 27 * z**4
    require(lead > 0, "positive leading coefficient")
    for l in (l0, l1):

        def test(p, l=l):
            return p * p * value(stationary(p, l), z)

        require(test(3) - 2 * test(2) + test(1) == 2 * l * lead, "convex quadratic")
        for p in (1, 4):
            require(test(p) < 0, "9/50 cutoff")
            print(f"  p={p}, lambda={l}, p^2 H(9/50) = {test(p)} < 0")
    c0 = Q(9, 10)
    den = value(D, z)
    c_min = 1 - 6 * z * z / (Q(19, 10) * den)
    a_max = value(V, z) / den
    require(c_min > c0 and a_max < l0, "bounds for c and A")
    require(c0 + l0 * Q(3, 4) > 1, "increasing in c")
    lower = (
        3
        * l0
        * l0
        * (1 + c0) ** 2
        * (1 + z) ** 2
        * (1 - 3 * z) ** 2
        / (32 * (2 * c0 + l0 * l0) * den)
    )
    require(lower == Q(28241130309987, 927923984000000), "printed slope fraction")
    require(lower > Q(3, 100), "slope cap")
    print(f"  c >= {c_min}, A <= {a_max}")
    print(f"  slope lower bound = {lower} > 3/100")


def entry(low, high):
    """Exact primal and dual certificates in dimension three."""
    print("Three-dimensional price")
    c = Q(64, 67)
    a = (1 + c) / 2
    b = (1 - c) / 2
    # W h0 = W h1 = F, W w = E, with E=(e+f)/sqrt(3), F=e-f.
    # e . Wu = f . Wv = (8+1)sqrt(3)/(2sqrt(67)).
    cos2 = Q((8 + 1) ** 2 * 3, 4 * 67)
    bound = 4 * a * cos2
    require(cos2 == Q(243, 268) and bound == Q(31833, 8978), "dual norm")
    # To match this witness minimize 2x + (c/a)y subject to
    # 3a^2/y + ab/x <= 1, where d is factored out of G.
    # The two Cauchy terms have ratio sqrt(3ac/(2ab)) = 8.
    require(3 * c / (2 * b) == 8**2, "Cauchy ratio")
    x = bound / (2 * 9)
    y = 8 * bound * a / (9 * c)
    ratios = (3 * a * a / y + a * b / x, 3 * b * b / x + a * b / y)
    require(ratios == (ONE, Q(17, 1179)), "two Schur tests")
    require(x > 0 and y > 0 and 2 * x + c * y / a == bound, "optimal weights")
    print(f"  x/d = {x}, y/d = {y}, dual bound/d = {bound}")
    print(f"  Schur ratios = {ratios[0]} and {ratios[1]}")
    # g_1 = 61/67. Its sine equals 16 sqrt(3)/67.
    g = 2 * c - 1
    require(1 - g * g == 3 * Q(16, 67) ** 2, "g_1")
    require(bound == (1 + c) * (1 + g / 2 + Q(3 * 16, 2 * 67)), "B(1)")
    slope = (1 - c * c) * (Q(61, 16) - 1) / 2
    require(slope == 45 * (1 - c * c) / 32 == bound - x - y, "B'(1)/d")

    def price_terms(s):
        d = 2 * lam(s)
        L = 2 * s - 4 * c * c
        residual = L - d * (x + y)
        E = (d * bound - L) / 2
        require(E == (d * (x - b * y / a) - residual) / 2, "explicit matrix entry")
        require(E == d * (1 + c) * Q(243, 268) - s + 2 * c * c, "published formula")
        return d, L, residual, E

    d, L, r, e = price_terms(BASE)
    D1, _, r1, e1 = price_terms(TOP)
    require(0 < Q(".2205") < r < r1, "PSD budget remainder")
    require(Q(".0070682410") < e1 < e < Q(".0070682411"), "entry interval")
    require(slope * D1 > Q(".015") > 2 * e, "endpoint derivative")
    # Direct B(0)<L, independent of the table, by squaring two positive sides.
    gap = 2 * L / (d * (1 + c)) - 2 - c
    require(gap > 0 and gap * gap > 3 * (1 - c * c), "B(0) < L")
    print("  B(0) < L < B(1), B'(1) > 0.015, L-x-y > 0.2205")
    e_low, e_high = price_terms(high)[-1], price_terms(low)[-1]
    n = e_low * 10**18
    floor = n.numerator // n.denominator
    interval = (Q(floor, 10**18), Q(floor + 1, 10**18))
    require(interval[0] < e_low < e_high < interval[1], "refined entry")
    bracket("min G_01", interval, 18)


def attainment(low, high):
    """Check explicit primal matrices for the maximizing examples, k>=2.

    See the explicit matrices in pinching.tex for the block decomposition. Endpoints for the zero
    of H are valid throughout [low,high] since H is affine in lambda.
    """
    print("Direct examples at the worst correction ratios")
    for k in (2, 3, 4):
        hs = [stationary(k, lam(s)) for s in (low, high)]
        zs = [grid_root(lambda z, h=h: -value(h, z), ZERO, Q(9, 50), 18) for h in hs]
        zl, zh = min(z[0] for z in zs), max(z[1] for z in zs)
        require(all(value(h, zl) > 0 > value(h, zh) for h in hs), "stationary interval")
        bracket(f"z_{k}", (zl, zh), 18)
        dl, dh = 2 * lam(high), 2 * lam(low)
        Dl, Dh = value(D, zl), value(D, zh)
        bl, bh = 3 * zl**2 / (k * Dl), 3 * zh**2 / (k * Dh)
        al, ah = 1 - bh, 1 - bl
        require(0 < bh < al and k * bh < 1, "record weights")
        require(bh * (3 * zh + THIRD) < al * (1 + zl), "second Schur ratio")
        # x,y,rho are the three primal weights. B is the dual objective.
        xh = 3 * dh * ah * zh * (1 + zh) / (k * Dl)
        yh = 3 * dh * ah * ah * (1 + zh)
        Ll, Lh = 2 * low - 4 * (2 * ah - 1) ** 2, 2 * high - 4 * (2 * al - 1) ** 2
        rhol = Ll - xh - yh
        Bl, Bh = 3 * dl * al * (1 + zl) ** 2 / Dh, 3 * dh * ah * (1 + zh) ** 2 / Dl
        ql, qh = (Bl - Lh) / (2 * (k - 1)), (Bh - Ll) / (2 * (k - 1))
        require(rhol > 0 and 0 < ql < qh, "primal prices and corrections")
        # Independent comparison with the same decimal bins as in the table.
        q = Q(("0.0075634324", "0.0528657379", "0.0592508770")[k - 2])
        require(q < ql < qh < q + UNIT, "direct primal/dual correction")
        rfloor = Q(rhol * 10**10 // 1, 10**10)
        print(
            f"  rho_{k} > {decimal(rfloor, 10)} and {decimal(q, 10)} < Tr R / N < {decimal(q + UNIT, 10)}"
        )


if __name__ == "__main__":
    calculus()
    low, high = thresholds()
    entry(low, high)
    attainment(low, high)
    print("PASS")
