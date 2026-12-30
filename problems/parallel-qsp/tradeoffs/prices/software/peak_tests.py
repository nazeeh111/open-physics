"""Independent checks for peak.py. Run python3 -BSO peak_tests.py.
All comparisons use exact integer or rational arithmetic.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import pairwise, product
from math import comb, factorial, lcm
from random import Random

from peak import Peak


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


# To check logarithms, independently sum -log(1-z) with z in [0,1/2].
# Fixed point powers rounded down lose < 2 units by induction. A term
# loses < 3 including the division. The remaining tail costs <= 1 unit.
P = 640
U = 1 << P


def reduced(a, b, precision=P):
    check(0 < b <= a <= 2 * b)
    if a == b:
        return (0, 0)
    z = 1 << precision
    total = 0
    for j in range(1, precision + 1):
        z = z * (a - b) // a
        total += z // j
    return total, total + 3 * precision + 1


LN2 = reduced(2, 1)


@cache
def log_exact(x):
    check(x > 0)
    n, d = x.numerator, x.denominator
    j = 0
    while n < d:
        n *= 2
        j -= 1
    while n >= 2 * d:
        d *= 2
        j += 1
    low, high = reduced(n, d)
    low += min(t * j for t in LN2)
    high += max(t * j for t in LN2)
    return (max(low, 0), high) if x >= 1 else (low, min(0, high))


def squared(site, x):
    a, b = site
    return (x - a) ** 2 + b * b


def value_bounds(engine, x, p):
    units = 1 << p
    values = engine.values(x, p)
    check(type(values) is tuple and len(values) == len(engine.sites))
    for v, z in zip(values, engine.sites, strict=True):
        lo, hi = log_exact(squared(z, x))
        check(
            type(v) is int and 2 * v * U <= lo * units <= hi * units <= 2 * (v + 2) * U,
            "distance",
            z,
            x,
            p,
            v,
        )
    return values


def at_point(sites, counts, x):
    logs = [
        log_exact(squared(z, x)) if n else (0, 0) for z, n in zip(sites, counts, strict=True)
    ]
    return tuple(
        sum(n * t for n, t in zip(counts, col, strict=True)) for col in zip(*logs)
    ) or (0, 0)


def certify(engine, counts, lower, upper):
    # Reference bounds are for twice the target log norm, in units of 1/U.
    lo, hi, x = engine.row(counts)
    p = engine.bits
    check(type(x) is Q and -1 <= x <= 1 and all(squared(z, x) > 0 for z in engine.sites))
    check(type(lo) is type(hi) is int and 0 <= hi - lo <= 2)
    check(
        2 * U * lo <= lower << p <= upper << p <= 2 * U * hi,
        "norm",
        engine.sites,
        counts,
        (lo, hi, x),
    )
    lx, hx = at_point(engine.sites, counts, x)
    if lx << p < 2 * U * lo and sum(counts) <= 100:
        # Handle exact cancellation of nonzero logarithms at a rational witness.
        y = Q(1)
        for z, n in zip(engine.sites, counts, strict=True):
            y *= squared(z, x) ** n
        lx, hx = log_exact(y)
    check(
        lx << p >= 2 * U * lo and hx << p <= 2 * U * hi,
        "lower witness",
        engine.sites,
        counts,
        x,
    )
    pts = engine.probes(counts)
    check(type(pts) is list and pts == sorted(set(pts)) and x in pts, "probe list")
    check(len(pts) <= 2 * sum(n > 0 for n in counts) + 1, "excess probes")
    for t in pts:
        check(type(t) is Q and -1 <= t <= 1 and all(squared(z, t) > 0 for z in engine.sites))
    if any(counts):
        cuts = sorted(
            {Q(-1), Q(1)}
            | {
                a
                for (a, b), n in zip(engine.sites, counts, strict=True)
                if n and not b and -1 < a < 1
            }
        )
        for left, right in pairwise(cuts):
            check(
                any(left <= t <= right for t in pts),
                "empty gap",
                engine.sites,
                counts,
                left,
                right,
            )
    value_bounds(engine, x, p)
    # Caller-owned probe lists cannot affect the caches.
    pts.clear()
    check(engine.probes(counts) and engine.row(counts) == (lo, hi, x))
    return x


def expanded(sites, counts, levels=98, endpoint=None):
    """Independent integer enclosure of the *entire squared polynomial*.

    Work on x=2y-1, in the homogeneous basis y^j(1-y)^(d-j).
    At small degree this check expands every factor.
    """
    scale = lcm(*(a.denominator for z in sites for a in z))
    c = [1]
    for (a, b), m in zip(sites, counts, strict=True):
        p, q = int(a * scale), int(b * scale)
        coeffs = [
            (scale + p) ** 2 + q * q,
            2 * (p * p + q * q - scale * scale),
            (scale - p) ** 2 + q * q,
        ]
        for _ in range(m):
            nxt = [0] * (len(c) + 2)
            for j, v in enumerate(c):
                for i, w in enumerate(coeffs):
                    nxt[i + j] += v * w
            c = nxt
    d = 2 * sum(counts)
    check(len(c) == d + 1)
    den = (factorial(d) * scale**d) << (levels * d)
    controls = [v * (den // (scale**d * comb(d, j))) for j, v in enumerate(c)]
    stack = [(controls, levels)]
    lo = hi = 0
    while stack:
        row, h = stack.pop()
        lo = max(lo, row[0], row[-1])
        if max(row) <= lo:
            continue
        if not h:
            hi = max(hi, max(row))
            continue
        left, right = [], []
        while row:
            left.append(row[0])
            right.append(row[-1])
            row = [(a + b) // 2 for a, b in pairwise(row)]
        stack.extend(
            sorted(((left, h - 1), (right[::-1], h - 1)), key=lambda pair: max(pair[0]))
        )
    check(lo > 0)
    if endpoint is not None:
        check(type(endpoint) is int and endpoint in (-1, 1))
        value = controls[0] if endpoint < 0 else controls[-1]
        check(
            value == max(lo, hi),
            "endpoint fails independent certificate",
            sites,
            counts,
            endpoint,
        )
    return log_exact(Q(lo, den))[0], log_exact(Q(max(lo, hi), den))[1]


def check_expanded(engine, counts):
    end = engine.endpoint(counts)
    bounds = expanded(engine.sites, counts, endpoint=end)
    certify(engine, counts, *bounds)
    check(engine.endpoint(counts) == end)
    return int(end is not None)


def small():
    total = 0
    ends = 0
    fixtures = [
        (((Q(2, 7), Q(3, 4)), (Q(-3, 5), Q(1, 10)), (Q(8, 9), Q(1, 5))), (9, 7, 4)),
        (((-1, 0), (Q(19, 20), Q(1, 100)), (0, 0)), (4, 5, 3)),
        (((-1, 0), (Q(1, 50), 0), (Q("0.999999999999"), 0), (1, 0)), (2, 6, 3, 1)),
        (((-1, 0), (1, 0), (Q(-3, 2), 0), (Q(1, 7), 0)), (1, 1, 1, 1)),
        (((0, 0), (-1, 0), (1, 0)), (4, 4, 4)),
        (((Q(-12, 25), 0), (Q(9, 10), 0)), (3, 1)),
    ]
    for sites, counts in fixtures:
        engine = Peak(sites)
        ends += check_expanded(engine, counts)
        total += 1
    # Every active subset occurs, including the empty subset.
    sites = ((-1, 0), (Q(-2, 5), Q(3, 8)), (0, 0), (Q(4, 7), Q(1, 3)), (1, 0))
    engine = Peak(sites, bits=72)
    for counts in product((0, 1), repeat=5):
        ends += check_expanded(engine, counts)
        total += 1
    rng = Random(36811)
    for j in range(48):
        k = rng.randrange(1, 6)
        sample = []
        while len(sample) < k:
            z = Q(rng.randrange(-15, 16), 8), Q(rng.choice([0, 0, 1, 2, 4, 10]), 9)
            if z not in sample:
                sample.append(z)
        engine = Peak(sample, bits=[0, 13, 56, 90][j % 4])
        counts = tuple(rng.randrange(4) for z in sample)
        ends += check_expanded(engine, counts)
        total += 1
    print(
        "Verified",
        total,
        "whole-polynomial enclosures including all 32 supports on five sites.",
    )
    check(ends > 0)
    print("Matched", ends, "endpoint certificates by exact polynomial expansion.")


def large():
    total = 0
    for n in [10**40 + 3, 10**95 + 9]:
        for m in (1, n - 1, n // 3, n // 2):
            sites = ((-1, 0), (1, 0), (Q(2 * m - n, n), 0))
            engine = Peak(sites)
            counts = (m, n - m, 0)
            # The exact maximizing abscissa is a forbidden inactive site.
            x = Q(2 * m - n, n)
            y = certify(engine, counts, *at_point(engine.sites, counts, x))
            check(x != y and len(engine.probes(counts)) == 1)
            total += 1
        for diff in [0, Q(1, 10**120), Q(-1, 10**120)]:
            sites = (
                (-Q(3, 4) - diff, Q(1, 4)),
                (Q(3, 4) + diff, Q(1, 4)),
                (-1, 0),
                (0, 0),
                (1, 0),
            )
            engine = Peak(sites, 121)
            counts = (n, n, 0, 0, 0)
            # The product of squared distances is convex in x².
            y = max(squared(sites[0], x) * squared(sites[1], x) for x in (0, 1))
            low, high = log_exact(y)
            certify(engine, counts, n * low, n * high)
            check(len(engine.probes(counts)) == 3)
            total += 1
        # Three complex sites produce an interior maximum flat to order four.
        # Relative to x=1/3 the product of squared distances is
        # y^6 - (39/16)y^4 + (25/16)^3. Its unique maximizer is y=0.
        centre = Q(1, 3)
        sites = (
            (centre - Q(3, 2), Q(1, 2)),
            (centre + Q(3, 2), Q(1, 2)),
            (centre, Q(5, 4)),
            (Q(1, 7), 0),
        )
        engine = Peak(sites)
        counts = (n, n, n, 0)
        y = certify(engine, counts, *at_point(engine.sites, counts, centre))
        check(abs(y - centre) < Q(1, 2**100))
        total += 1
    print(
        "Verified", total, "large rows, including 96-digit multiplicities and a flat maximum."
    )


def probe_checks():
    # Five tiny imaginary parts give six separate local maxima. Opposite
    # signs at a_i +/- b_i force nine critical points. This already uses
    # the full degree of the derivative numerator.
    a = [Q(-7, 8), Q(-3, 7), Q(1, 13), Q(5, 8), Q(9, 10)]
    b = Q(1, 10**28)
    counts = tuple(10**40 + i for i in range(5))

    def slope(t, imag):
        return sum(
            m * (t - r) / ((t - r) ** 2 + imag**2) for r, m in zip(a, counts, strict=True)
        )

    check(all(slope(x - b, b) < 0 < slope(x + b, b) for x in a))
    for imag in (b, 0):
        engine = Peak(tuple((x, imag) for x in a))
        pts = engine.probes(counts)
        check(len(pts) == 6 and pts[0] == -1 and pts[-1] == 1)
        radius = Q(1, 1 << 300)
        for (left, right), t in zip(pairwise(a), pts[1:-1], strict=True):
            check(
                left + imag < t < right - imag
                and slope(t - radius, imag) > 0 > slope(t + radius, imag)
            )
    # A real gap may be much narrower than the nominal Markov resolution.
    eps = Q(1, 10**180)
    engine = Peak(((-eps, 0), (eps, 0), (0, 0)))
    pts = engine.probes((1, 1, 0))
    check(len(pts) == 3 and -eps < pts[1] < eps and pts[1] != 0)
    # An unresolved non-real cluster occurs on an odd-denominator grid.
    x = Q(1, 3)
    engine = Peak(((x - eps, eps**2), (x, eps**2), (x + eps, eps**2), (Q(1, 7), 0)))
    row = (1, 1, 1, 0)
    certify(engine, row, *expanded(engine.sites, row))
    check(any(abs(t - x) < Q(1, 1 << 45) for t in engine.probes(row)))
    # Stationary domain endpoint, and an unused pole exactly there.
    engine = Peak(((-3, 0), (1, 0), (-1, 0)))
    row = (1, 1, 0)
    t = certify(engine, row, *expanded(engine.sites, row))
    check(t > -1 and t + 1 < Q(1, 1 << 90))
    check(Peak(()).row(()) == (0, 0, Q(0)))
    empty = Peak(((-1, 0), (0, 0), (1, 0)))
    certify(empty, (0, 0, 0), 0, 0)
    print("Verified real and complex peak coverage, tiny gaps, endpoints and empty rows.")


def plane_checks():
    # A probe at an inactive real site would invalidate a cut at another row.
    sites = ((-1, 0), (1, 0), (0, 0), (Q(1, 5), Q(4, 7)))
    engine = Peak(sites, 80)
    n = (2, 3, 1, 1)
    counts = list(product(*(range(t + 1) for t in n)))
    values = {}
    for u in counts:
        v = tuple(t - h for t, h in zip(n, u, strict=True))
        a = expanded(engine.sites, u, 70)
        b = expanded(engine.sites, v, 70)
        values[u] = (a[0] + b[0], a[1] + b[1])
    planes = 0
    for u in [(2, 2, 0, 0), (0, 1, 1, 1), (0, 0, 0, 0), (2, 3, 1, 1)]:
        v = tuple(t - h for t, h in zip(n, u, strict=True))
        for x, y in product(engine.probes(u), engine.probes(v)):
            c, d = engine.values(x, 64), engine.values(y, 64)
            for w, (lower, _) in values.items():
                # Linear form at the trial split w plus the complementary constants.
                cut = sum(k * (a - b) + m * b for k, a, b, m in zip(w, c, d, n, strict=True))
                check(cut * 2 * U <= lower << 64, "invalid supporting plane", x, y, w)
                planes += 1
    print("Verified", planes, "supporting inequalities on complementary rows.")


def endpoint_checks():
    # This split attains K=1 because -1 maximizes both factors.
    sites = ((Q(-3, 7), Q(1, 2)), (Q(4, 5), 0), (Q(-1, 2), 0), (1, 0))
    for sign in (-1, 1):
        engine = Peak(tuple((-sign * a, b) for a, b in sites))
        for counts in [(1, 0, 2, 2), (0, 1, 2, 1), (1, 1, 4, 3)]:
            check(engine.endpoint(counts) == sign)
            check_expanded(engine, counts)
    # At a stationary endpoint, exclude the site for logarithm cuts but
    # certify exact endpoint attainment using only the active factors.
    for sign in (-1, 1):
        engine = Peak(((3 * sign, 0), (-sign, 0), (sign, 0)))
        counts = (1, 1, 0)
        check(engine.endpoint(counts) == sign and sign not in engine.probes(counts))
        check_expanded(engine, counts)
        check(engine.endpoint((10**40, 10**40, 0)) == sign)
    check(Peak(()).endpoint(()) == -1)
    check(Peak(((0, 0),)).endpoint((5,)) is None)
    check(Peak(((Q(-3, 4), Q(1, 4)), (Q(3, 4), Q(1, 4)))).endpoint((1, 1)) is None)
    # A unique critical point at distance delta from the endpoint cannot
    # be promoted to the endpoint, even if delta is below the resolution.
    delta = Q(1, 10**120)
    for sign in (-1, 1):
        engine = Peak((((3 - 2 * delta) * sign, 0), (-sign, 0), (sign, 0)))
        check(engine.endpoint((1, 1, 0)) is None)
    # In this family the endpoint is itself a local maximum. The adjacent
    # unresolved cell also contains a strictly larger interior maximum.
    # At distance t from c the squared product is
    # (t^4 - 16*t^2 + 100)*(t^2 + (5/2-delta^2)^2).
    for sign, omit in product((-1, 1), (False, True)):
        c = sign * (1 - delta)
        z = ((c - 3, 1), (c + 3, 1), (c, Q(5, 2) - delta**2))

        def exact(t, sites=z):
            return squared(sites[0], t) * squared(sites[1], t) * squared(sites[2], t)

        check(exact(c - 2 * sign * delta) > exact(sign) > exact(-sign))
        counts = (1, 1, 1, 0) if omit else (1, 1, 1)
        engine = Peak(z + ((sign, 0),) if omit else z)
        probes = engine.probes(counts)
        check(len(probes) == 2 and (sign in probes) != omit)
        check(all(abs(x - sign) < Q(1, 1 << 45) for x in probes))
        check(engine.endpoint(counts) is None, "adjacent interior competitor lost")
    print(
        "Verified exact endpoints and rejected ties, near endpoints and unresolved neighbors."
    )


def logs_and_failures():
    values = 0
    for p in (0, 1, 17, 90, 241, 371):
        for j in (1, 8, 127, 352, 997):
            d = 1 << j
            engine = Peak(((0, 0), (1, Q(1, d)), (-d, 0), (Q(-1, d), Q(3, 8))))
            for x in (Q(1), Q(d - 1, d), Q(d + 1, d), Q(1, d), Q(-7, 11)):
                values += len(value_bounds(engine, x, p))
    engine = Peak(((0, 0), (1, 0)))
    reject = [
        (Peak, (((1, 0), (Q(1), Q(0))),)),
        (Peak, (((1, -1),),)),
        (Peak, (((1, 0.5),),)),
        (Peak, (((True, 0),),)),
        (Peak, (((0, 1),), -1)),
        (Peak, (((0, 0),), False)),
        (engine.row, ((1,),)),
        (engine.row, ((1, -1),)),
        (engine.row, ((0, True),)),
        (engine.probes, ((1, Q(1)),)),
        (engine.endpoint, ((False, 1),)),
        (engine.values, (Q(0), 90)),
        (engine.values, (Q(1), 90)),
        (engine.values, (Q(1, 2), True)),
        (engine.values, (Q(1, 2), -1)),
        (engine.values, (0.5, 90)),
    ]
    # Preload valid cache keys numerically equal to some invalid probes.
    engine.row((0, 1))
    engine.probes((1, 1))
    engine.endpoint((0, 1))
    engine.values(Q(1, 2), 1)
    for fn, args in reject:
        try:
            fn(*args)
        except ValueError:
            continue
        raise ArithmeticError("accepted invalid input", fn, args)
    print("Verified", values, "log bounds and rejected", len(reject), "invalid requests.")
    # At either endpoint this row attains 2**(n/2), so log(2) suffices.
    bits = 4096
    n = 10**40 + 1
    high = bits + n.bit_length() + 32
    l, h = reduced(2, 1, high)
    engine = Peak(((0, 1),), bits)
    lo, hi, x = engine.row((n,))
    check(abs(x) == 1 and 0 <= hi - lo <= 2)
    check(lo << (high + 1 - bits) <= l * n <= h * n <= hi << (high + 1 - bits), "4096-bit norm")
    print("Verified a 4096-bit norm at multiplicity above 10^40.")


if __name__ == "__main__":
    small()
    large()
    probe_checks()
    plane_checks()
    endpoint_checks()
    logs_and_failures()
