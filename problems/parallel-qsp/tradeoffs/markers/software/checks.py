"""Exact checks of the illustrated marker example and the finite inequalities.

Use python3 -BSO software/checks.py. Only the standard library is required.
These checks complement the analytical bounds. In particular they do not
implement all steps of the tree construction.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, lcm, prod
from random import Random


def check(condition):
    if not condition:
        raise ArithmeticError("check failed")


def floor_root(x, n, scale):
    """Return consecutive decimal grid points enclosing x^(1/n)."""
    lo, hi = 0, scale
    while Q(hi, scale) ** n <= x:
        hi *= 2
    while hi > lo + 1:
        mid = (hi + lo) // 2
        if Q(mid, scale) ** n <= x:
            lo = mid
        else:
            hi = mid
    return Q(lo, scale), Q(hi, scale)


def show(q, upward=False):
    """Round outwards to six decimal places."""
    u = q * 10**6
    p = -(-u.numerator // u.denominator) if upward else u.numerator // u.denominator
    return f"{'-' if p < 0 else ''}{abs(p) // 10**6}.{abs(p) % 10**6:06d}"


def interval(a, b):
    check(a <= b)
    return "[" + show(a) + "," + show(b, True) + "]"


def degree_eight():
    n = 8
    unit = 10**20
    bl, bu = floor_root(n, n - 1, unit)
    al, au = (bl - 1) / (bl + 1), (bu - 1) / (bu + 1)
    # Check both mixed maxima, the root, and K2 to six decimals.
    for j in (4, 8):
        check((1 + au) ** j * Q(j - 1, j) ** (j - 1) / j < 2 * (1 - au) ** (j - 1))
    print("degree 8, a", interval(al, au), "K2", interval(bl**4, bu**4))
    elo = sum(Q(1, factorial(j)) for j in range(27))
    ehi = elo + Q(2, factorial(27))
    tl = (2 * elo * (1 - au) ** 7) ** 2
    tu = (2 * ehi * (1 - al) ** 7) ** 2
    output = []
    for x in (-1, 0, 1):
        p = (x + 1) ** 2
        l, u = sorted(((x - al) ** 2, (x - au) ** 2))

        def lhs(y, t, p=p):
            return (p + y * y) * (t + y * y) ** 7

        check(lhs(0, u) < tl)
        cap = lhs(1, u) <= tl
        check(cap or tu < lhs(1, l))
        lo, hi = Q(int(cap)), Q(1)
        for _ in range(0 if cap else 50):
            y = (lo + hi) / 2
            if lhs(y, u) < tl:
                lo = y
            elif lhs(y, l) > tu:
                hi = y
            else:
                raise ArithmeticError("root interval precision insufficient")
        rl = floor_root(min(p, l) + lo**2, 2, unit)[0]
        ru = floor_root(min(p, u) + hi**2, 2, unit)[1]
        check(ru - rl < Q(1, 10**10))
        log = (
            x,
            interval(lo, hi),
            interval(rl, ru),
            interval(max(-1, x - ru), max(-1, x - rl)),
            interval(min(1, x + rl), min(1, x + ru)),
        )
        output.append(log)
        print("test, height, radius, endpoints", *log)
    check(
        [item[3:] for item in output]
        == [
            ("[-1.000000,-1.000000]", "[-0.570521,-0.570520]"),
            ("[-1.000000,-1.000000]", "[1.000000,1.000000]"),
            ("[0.020489,0.020490]", "[1.000000,1.000000]"),
        ]
    )
    check(
        [item[1:3] for item in output]
        == [
            ("[0.429479,0.429480]", "[0.429479,0.429480]"),
            ("[1.000000,1.000000]", "[1.010812,1.010813]"),
            ("[0.482283,0.482284]", "[0.979510,0.979511]"),
        ]
    )
    check(interval(al, au) == "[0.147448,0.147449]")
    check(interval(bl**4, bu**4) == "[3.281341,3.281342]")


def moved_roots():
    """Bound every choice of the factor containing -1 by rational inequalities."""
    for n in (4, 6, 8, 12, 16, 32, 64, 128, 256, 512):
        b0, b1 = floor_root(n, n - 1, 10**20)
        a0, a1 = (b0 - 1) / (b0 + 1), (b1 - 1) / (b1 + 1)
        s = a1 + Q(1, n**6)
        check(s - a0 < 1 - s and (1 + a1) / (1 - a1) == b1)
        for m in (n, n // 2):
            check((1 + s) ** m / m < 2 * (1 - s) ** (m - 1))
            check((1 + s) * (s - a0) ** (m - 1) < 2 * (1 - s) ** (m - 1))
        # The lower ratio uses b0. Its exact value with the true base
        # is at least sqrt(n), so insist on the stronger rounded check.
        check(b0**n > n)
        prev = a1
        for i in range(1, n):
            x = a1 + Q(i, n**7)
            check(a0 < x <= a0 + Q(1, n**6))
            check(prev < x)
            check((1 + prev) / (1 - prev) < (1 + x) / (1 - x))
            prev = x
        # The root at -1 and the projected center a cover every test.
        # Markov's inequality for real polynomials gives h >= n^-2.
        check(Q(1, n**4) >= Q(4, n**6))
    print("10 checks of distinct real root clusters")


def bernstein_norm(roots, den):
    """Prove the exact norm via Bernstein control points on closed intervals.

    The roots and both interval ends are measured in units 1/den.
    The sample bound comes from the two endpoints of the full interval.
    A subdivision doubles every coordinate to keep the calculations integral.
    """
    n = len(roots)
    value = max(abs(prod(x - z for z in roots)) for x in (-den, den))
    stack = [(-den, den, 0)]
    visits = 0
    while stack:
        left, right, level = stack.pop()
        visits += 1
        raw = [1]
        for z in roots:
            z = z << level
            raw = [
                (left - z) * a + (right - z) * b
                for a, b in zip(raw + [0], [0] + raw, strict=True)
            ]
        cap = value << (level * n)
        if all(abs(d) <= cap * comb(n, i) for i, d in enumerate(raw)):
            continue
        check(level < 20)
        stack.append((left * 2, left + right, level + 1))
        stack.append((left + right, 2 * right, level + 1))
    return value, visits


def exhaustive():
    """Enumerate splits, independently bounding every continuous norm."""
    comparisons = visits = 0
    for n in (4, 6, 8, 10, 12):
        q = n // 2
        b0, b1 = floor_root(n, n - 1, 10**20)
        a0, a1 = (b0 - 1) / (b0 + 1), (b1 - 1) / (b1 + 1)
        d = lcm(a1.denominator, n**7)
        sites = tuple(int(d * (a1 + Q(i, n**7))) for i in range(1, n))
        check(Q(sites[0], d) >= a1 and Q(sites[-1], d) <= a0 + Q(1, n**6))
        check(len(set(sites)) == n - 1)
        full, cells = bernstein_norm((-d, *sites), d)
        visits += cells
        chosen = sites[:q]
        predicted = prod(Q(d + z, d - z) for z in chosen)
        minimum = None
        for pure in combinations(sites, q):
            mixed = (-d, *(z for z in sites if z not in pure))
            check(len(mixed) == q)
            f, u = bernstein_norm(pure, d)
            g, v = bernstein_norm(mixed, d)
            visits += u + v
            ratio = Q(f * g, full)
            check(ratio == prod(Q(d + z, d - z) for z in pure))
            check((ratio == predicted) == (pure == chosen))
            minimum = ratio if minimum is None else min(minimum, ratio)
            comparisons += 1
        check(minimum == predicted and minimum**2 > n)
    check(comparisons == 636)
    print("exhaustive balanced splits and Bernstein cells", comparisons, visits)


def middle():
    # After division by a^2 y^2 the worst endpoint is y/a = 9/10.
    eps = Q(1, 500)
    rho = Q(9, 10)
    deficit = (
        2 * (1 - eps**2)
        - (1 + eps**2) ** 2 / rho**2
        - 4 * Q(1, 100000) ** 2 * (1 + 3 / rho) ** 2
    )
    check(deficit > Q(3, 4))
    eta = Q(1, 100)
    loss = eta**2 / (6 * (1 - eta / rho) ** 2)
    check(loss < deficit / 8)
    check(loss < Q(1, 50000))
    print("two-probe deficit > 3/4, average loss < 1/50000")


def interval_bounds():
    # Robust comparison when x lies on the common endpoint of two cells.
    count = 0
    for i, j, u, r in product(range(-12, 13), range(-12, 13), range(1, 17), range(1, 17)):
        if i >= j:
            continue
        d = max(i, -j, 0)
        b = max(d, r)
        if b < u:
            continue
        ell = j - i
        ratio = Q(u + abs(i), u) * Q(u + abs(j), u) if i <= 0 <= j else Q(u + d + ell, u + d)
        check(1 + Q(ell, b) <= ratio**2)
        count += 1
    # If a child has a point in the inner quarter of the eligible
    # margin, its extreme projection bounds the test's distance to
    # the facing edge even when the other edge is inherited.
    tested = 0
    # Use nonzero fractional displacements on both sides of the test,
    # as well as the case when the two horizontal coordinates agree.
    for x, j, g in product(range(1, 128), range(-15, 16), range(5)):
        d = min(x, 128 - x)
        p = Q(x) + Q(j * d, 4096)
        check(4 * 64 * abs(x - p) < d)
        sep = 128 - p + g
        check(128 - x <= 2 * sep and d <= 2 * sep)
        tested += 1
    check((count, tested) == (42230, 19685))
    print("interval and reversal checks", count, tested)


def signs():
    # Disjoint even reservations across descendant owners. Check all
    # binary parities and both statuses of two paired requests,
    # one odd singleton, two free atoms and the distant remainder.
    count = 0

    def signed_pair(status, flip):
        return [1, 1, -1, -1] if status else [flip, -flip]

    for bits in product([0, 1], repeat=11):
        p, q, fa, fb, un, ok, ca, cb, fr, dist, second = bits
        signs = signed_pair(p, 2 * fa - 1) + signed_pair(q, 2 * fb - 1)
        core = ca
        if ca:
            signs.append(1)
        for present, reset in ((cb, False), (un, ok), (fr, False)):
            if not present:
                continue
            charge = 1 - 2 * core
            signs.extend([1, -1, charge] if reset else [charge])
            core += charge
            check(core in (0, 1))
        check(sum(signs) == core)
        s = sum(signs) + second - dist
        check(any(abs(s + a + b) <= 1 for a, b in product((-1, 1), repeat=2)))
        check(all(abs(z) == 1 for z in signs))
        count += 1
    check(count == 2048)
    print("signed combinations", count)


def controls():
    # Pair distinct physical copies on adjacent control levels. Both
    # completed values and full sums at intermediate depths are checked
    # independently, with integer depths to stress exact cancellation.
    rng = Random(446103)
    m = 24
    successes = failures = checks = 0
    errors = []
    for run in range(15):
        y, budget, allow = 0, 0, 40
        physical = []
        synthetic = []
        tests = {0}
        left = 100
        for i in range(48):
            length = 2**i * 128 if run < 2 and i < 13 else rng.randrange(128, 4000)
            right = left + length
            deep = [right + rng.randrange(-2, 3) for _ in range(m)]
            near = [left + rng.randrange(-2, 3) for _ in range(m)]
            vals = [d - a for d, a in zip(deep, near)]
            options = [2 * sum(vals[:j]) - sum(vals) for j in range(m + 1)]
            check(max(v - u for u, v in zip(options, options[1:])) <= 2 * length + 8)
            change = rng.choice((0, length)) + rng.randrange(-10, 11)
            B = budget + length - rng.randrange(8)
            before = y + change
            if B + 2 * allow >= 2 * length + 8:
                choices = [
                    j for j, z in enumerate(options) if -allow <= before + z <= B + allow
                ]
                check(choices)
                j = rng.choice(choices)
                successes += 1
            else:
                j = m // 2
                allow += 120
                check(2 * B >= 3 * budget + 2)
                failures += 1
            z = options[j]
            check(j == m // 2 or abs(z) >= length)
            y = before + z
            check(-allow <= y <= B + allow)
            budget = B
            for k, (a, d) in enumerate(zip(near, deep)):
                sig = 1 if k < j else -1
                physical.extend(((a, -sig), (d, sig)))
            synthetic.append((left, right, z))
            tests.update(
                (left - 2, left, left + 2, (left + right) // 2, right - 2, right, right + 2)
            )
            left = right
        check(sum(sig for _, sig in physical) == 0)
        # Sum signed atoms directly, then sweep through ordered depths.
        # A pair contributes a piecewise linear ramp between its two atoms.
        events = {}
        for u, sig in physical:
            events[u] = events.get(u, 0) + sig
        events = sorted(events.items())
        i, j, slope, intercept, completed = 0, 0, 0, 0, 0
        for t in sorted(tests):
            while i < len(events) and events[i][0] <= t:
                u, sig = events[i]
                slope -= sig
                intercept += u * sig
                i += 1
            actual = intercept + slope * t
            while j < len(synthetic) and synthetic[j][1] <= t:
                completed += synthetic[j][2]
                j += 1
            ref = Q(completed)
            if j < len(synthetic):
                a, b, z = synthetic[j]
                ref += z * max(0, Q(t - a, b - a))
            if t in (0, 100, left - 2, left + 2):
                check(actual == sum(sig * min(u, t) for u, sig in physical))
                check(ref == sum(z * min(1, max(0, Q(t - a, b - a))) for a, b, z in synthetic))
            errors.append(abs(actual - ref))
            check(errors[-1] < 16 * m)
            checks += 1
        check(actual == sum(z for a, b, z in synthetic))
    check(successes + failures == 720 and checks == 2940)
    print(
        "successful and failed width tests, depth checks, max ramp error",
        successes,
        failures,
        checks,
        show(max(errors), True),
    )


def inherited_cuts():
    # A near endpoint may be repeatedly inherited. (Radii below are
    # exact integer logs, decreasing one or more units on every step.)
    rng = Random(208720)
    chains = 0
    for n in range(1, 128):
        for _ in range(50):
            W = 100 * n
            W0 = W
            spans = []
            for _ in range(n):
                v = W - rng.randrange(1, 62)
                g = W - rng.randrange(1, 74)
                spans.append((max(v, g), W))
                W = v - rng.randrange(1, 12)
            spans.append((v - 73, v))
            check(sum(b - a for a, b in spans) <= W0 - min(a for a, b in spans))
            check(all(a >= d for (a, b), (c, d) in zip(spans, spans[1:])))
            chains += 1
    check(chains == 6350)
    print("inherited-boundary chains", chains)


def sample_gap():
    near = [14, 13, 11, 10]
    deep = [89, 93, 93, 95]
    actual = [b - a for a, b in zip(near, deep, strict=True)]
    z = [2 * sum(actual[:j]) - sum(actual) for j in range(len(actual) + 1)]
    for t, target in ((12, 0), (14, Q(-15, 8)), (44, 0), (89, Q(45, 16)), (92, 0)):
        raw = min(t, 89) - min(t, 14)
        linear = 75 * min(1, max(0, Q(t - 12, 80)))
        check(raw - linear == target)
    check(z == [-322, -172, -12, 152, 322])
    check(max(v - u for u, v in zip(z, z[1:])) == 170)
    check([v for v in z if 120 <= v <= 300] == [152])
    print("four pairs in one gap", z)


if __name__ == "__main__":
    degree_eight()
    moved_roots()
    exhaustive()
    middle()
    interval_bounds()
    signs()
    sample_gap()
    controls()
    inherited_cuts()
