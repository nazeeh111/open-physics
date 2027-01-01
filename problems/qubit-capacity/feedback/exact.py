"""Rational and integer checks for How many feedback bits does a distilled ebit cost?

Run with Python 3.11 or later. No external packages or data are used.
"""

from fractions import Fraction as F
from math import comb, factorial, prod

Q = F(4873, 20000)
LAW = (1 - Q,) + (Q / 3,) * 3


def log_interval(x, terms=64):
    """Natural log from the atanh expansion, with absolute geometric tail."""
    z = (x - 1) / (x + 1)
    assert isinstance(z, F) and abs(z) < 1
    value = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    error = 2 * abs(z) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    # Round outwards to keep the power-series denominators small.
    unit = 10**24
    return F((value - error) * unit // 1, unit), F((value + error) * unit // 1 + 1, unit)


def exp_interval(x, terms=24):
    """For |x|<=1 the absolute Taylor remainder is at most e/(terms!)."""
    assert isinstance(x, F) and abs(x) <= 1
    value = sum(x**j / factorial(j) for j in range(terms))
    error = F(3, factorial(terms))
    return value - error, value + error


def bell_moment(b):
    lower = upper = F(0)
    for p in LAW:
        lo, hi = log_interval(2 * p)
        lower += p * exp_interval(b * lo)[0]
        upper += p * exp_interval(b * hi)[1]
    return lower, upper


def order_check():
    assert sum(LAW) == 1
    lo, hi = F("0.32302831"), F("0.32302832")
    low = bell_moment(lo)
    high = bell_moment(hi)
    assert high[0] > 1 > low[1]
    assert max(low[1] - low[0], high[1] - high[0]) < F(1, 10**18)
    # At b=1 the test reduces to twice the purity and must fail here.
    assert 2 * sum(p * p for p in LAW) > 1
    # Convert only the quoted angular upper bound. Its derivation is separate.
    xi_bound = F("0.231249261134")
    assert F("0.300811") < xi_bound / (1 - xi_bound) < F("0.300812")
    print("Single-use Bell crossing certified in (0.32302831, 0.32302832).")


def filtering():
    """Match both projected probabilities, including the contribution orthogonal to Bell."""
    for dim in (2, 3, 4, 9, 17):
        for k in range(1, dim + 1):
            for f in (F(1), F(0), F(3, 5), F(1, dim), LAW[0] ** 2):
                for p in (F(1), F(1, 9)):
                    # Trace and overlap by direct summation of matching entries.
                    den = dim**2 - 1
                    diag = (1 - f) / den
                    bell_entry = (f - diag) / dim
                    trace = sum(diag + (i == j) * bell_entry
                                for i in range(k) for j in range(k))
                    score = sum((i == j) * diag + bell_entry
                                for i in range(k) for j in range(k)) / k
                    alice = F(k, dim)
                    p2 = p * (f + (1 - f) * F(dim * k - 1, den))
                    h2 = p * (f + (1 - f) * F(dim - k, k * den))
                    assert p * trace == alice * p2
                    assert p * score == alice * h2
                    assert p * f <= h2 <= p2 <= p
                    if (dim, k, f, p) == (4, 2, LAW[0] ** 2, 1):
                        assert p2 == F("0.771768172") and h2 == F("0.600594301")
                        # Omitting the normalization by Alice's pass changes both answers.
                        assert p2 != trace and h2 != score
    # Large exponent example. floor(log2((2*f)^m)) uses integer bit lengths.
    m, root = 10000, 100
    dim = 2**m
    h = LAW[0] ** m
    y = dim * h
    ell = (y.numerator // y.denominator).bit_length() - 1
    assert 2**ell <= y < 2 ** (ell + 1)
    k = 2 ** (ell - root)
    p2 = h + (1 - h) * F(dim * k - 1, dim**2 - 1)
    assert 1 < p2 / h <= 1 + F(1, 2**root)
    print("Filtered scores agree, including a 10000-copy error bound below 2^-100.")


def budget_and_erasures():
    """Check the list estimate, the example in the figure and the erasure identity."""
    assert F(1, 4) ** 2 == F(2**4, 2**8)
    assert F(1, 16) + (1 - F(1, 16)) * F(4, 8) == F(17, 32)
    for c in range(7):
        count = 2**c
        for p in (F(1, 19), F(1, 3), F(3, 4), F(1), LAW[0], F(1, count)):
            for f in (F(3, 4), F(1), LAW[0]):
                h = f * p
                score = sum(h * (1 - p) ** i for i in range(count))
                benchmark = min(f, count * h)
                assert score == f * (1 - (1 - p) ** count)
                ratio = 1 - (1 - F(1, count)) ** count
                assert score >= ratio * benchmark
                if p == F(1, count):
                    assert score == ratio * benchmark
                # Rational lower and upper bracketing of 1-exp(-1).
                lo, hi = exp_interval(F(-1))
                assert (1 - lo) * benchmark <= score <= benchmark
                assert 1 - hi > F(63, 100)
    for dim in range(2, 18):
        for u in (F(1, 100), F(1, 7), F(1, 2), F(1)):
            mass = [comb(dim, j) * u**j * (1 - u)**(dim - j)
                    for j in range(dim + 1)]
            p = sum(w * F(j, dim) for j, w in enumerate(mass))
            h = sum(w * F(j, dim) ** 2 for j, w in enumerate(mass))
            assert p == u and h == u**2 + u * (1 - u) / dim
            assert dim * h > p
            if u < 1:
                # A surviving excitation does not imply perfect conditional fidelity.
                assert h < p and h > p**2
    print("Feedback budget, first-success lists and erasure scores passed.")


def falling(n, k):
    assert 0 <= k <= n
    return prod(range(n - k + 1, n + 1))


def spin_B(n, twice_z):
    assert 0 <= twice_z <= n and (n - twice_z) % 2 == 0
    return F(comb(n, (n - twice_z) // 2), (n + twice_z) // 2 + 1)


def check_spin_weights():
    for m in range(4, 68, 2):
        for ell in range(m // 4 + 1):
            ratios = []
            total = F(0)
            for z in range(ell % 2, ell + 1, 2):
                direct = 2**ell * spin_B(m - ell, z) / spin_B(m, 0)
                via_counts = F(2**ell * falling(m // 2, (ell + z) // 2)
                               * falling(m // 2 + 1, (ell - z) // 2), falling(m, ell))
                assert direct == via_counts
                ratios.append(direct)
                total += direct * F((z + 1) ** 2, 2**ell) * spin_B(ell, z)
            assert total == 1
            assert min(ratios) == F(2**ell * falling(m // 2, ell), falling(m, ell))
            assert max(ratios) <= F(m + 2, m - ell + 1)**ell
    print("All free-spin weights and extrema through m=66 passed.")


def repeat_moments(r, k):
    """Count ordered samples from r quartets by number of distinct quartets hit."""
    ways = {0: 1}
    upper = F(1)
    for a in range(k + 1):
        total = falling(4 * r, a)
        assert sum(ways.values()) == total
        assert ways[a] == 4**a * falling(r, a)
        moment = F(sum(w * 16 ** (a - distinct) for distinct, w in ways.items()), total)
        assert 1 <= moment <= upper
        if a >= 2:
            assert ways[a] < total and moment > 1  # A collision-free model would miss this.
        next_ways = {}
        for distinct, count in ways.items():
            new = count * 4 * (r - distinct)
            repeated = count * (4 * distinct - a)
            next_ways[distinct + 1] = next_ways.get(distinct + 1, 0) + new
            if repeated:
                next_ways[distinct] = next_ways.get(distinct, 0) + repeated
        ways = next_ways
        upper *= 1 + F(15 * (a + 1), r)


def check_target_counts():
    n, r = 60000, 4873
    m = n - 4 * r
    assert F(3 * r, n) == Q and F(m, n) == F(10127, 15000)
    assert (n - 3 * r, r, r, r) == (45381, 4873, 4873, 4873)
    k = 244
    assert k * k <= n < (k + 1)**2 and k <= min(m // 4, r // 2)
    repeat_moments(r, k)
    for ell in range(k + 1):
        a = k - ell
        exact = F(falling(m, ell) * 4**a * falling(r, a), falling(n, k))
        all_hits = F(falling(m, ell) * falling(4 * r, a), falling(n, k))
        iid = F(m, n)**ell * F(4 * r, n)**a
        # These products bracket the coefficients before conversion to exponentials.
        assert exact / iid >= F(falling(m, ell), m**ell) * F(falling(r, a), r**a)
        assert exact <= all_hits <= iid * F(n**k, falling(n, k))
    print("At n=60000, k=244, all 245 subset sizes and repeated-quartet moments passed.")


def two_pair_chart():
    """Exact scalar eigenvalues and relative changes in Figure 2."""
    n, r = 60000, 4873
    m = n - 4*r
    t = F(m, n)
    u, v = F(m * (m - 1), n * (n - 1)), F(12 * r, n * (n - 1))
    rest = (1 - u - v) / 16
    r0 = F(m + 2, m - 1)
    r1 = F(m - 2, m - 1)
    actual = (u*r0/4 + rest, v/6 + rest, u*r1/12 + rest)
    common = ((1 + 3*t*t)/16, (1 - t*t)/16, (3 + t*t)/48)
    for values in (actual, common):
        assert values[0] + 6*values[1] + 9*values[2] == 1
    changes = [(a/c - 1)*10**6 for a, c in zip(actual, common)]
    simplified = ((3*t*t + 12*t - 3)/(1 + 3*t*t), (5+t)/(1+t),
                  (t*t + 4*t - 9)/(3+t*t))
    assert changes == [z*10**6/(n-1) for z in simplified]
    assert [round(z, 2) for z in changes] == list(map(F, ("45.54", "56.47", "-28.18")))
    assert [round(z, 4) for z in changes] == list(map(F, ("45.5428", "56.4654", "-28.1833")))
    # Independent rotations make all eigenvalues 1/16, changing every value.
    assert all(x != F(1, 16) for x in common)
    print("Two-pair relative changes in ppm: +45.54, +56.47, -28.18.")


def convex_curve():
    """Check the convex minimization and its dual on a finite test menu.

    These points have d=1024 and p=2^(-10x), f=2^(-10y).
    They test the scalar identity, not a claimed optimization over a channel.
    """
    points = [(F(a, 10), F(b, 10)) for a, b in ((0, 8), (2, 6), (3, 7), (7, 3), (15, 0))]
    lines = {F(0), F(1)}
    for x, y in points:
        for u, v in points:
            if x != u and 0 <= (v-y)/(x-u) <= 1:
                lines.add((v-y)/(x-u))
    theta = {s: min(y+s*x for x, y in points) for s in lines}
    strict = False
    for j in range(41):
        r = F(j, 20)
        vertex = min(y + max(x-r, 0) for x, y in points)
        # The minimum is at a vertex or where an edge crosses x=r.
        values = [vertex]
        for x, y in points:
            for u, v in points:
                if x < r < u:
                    values.append(((u-r)*y + (r-x)*v)/(u-x))
        primal = min(values)
        dual = max(val-s*r for s, val in theta.items())
        assert primal == dual
        strict |= primal < vertex
    assert strict  # Removing time sharing changes an answer.
    print("41 exact primal and dual feedback-curve evaluations agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    order_check()
    filtering()
    budget_and_erasures()
    check_spin_weights()
    check_target_counts()
    two_pair_chart()
    convex_curve()
    print("All exact checks and negative controls passed.")
