"""Exact checks for the two-factor estimates with distant roots.

Run python3 -BSO effective_check.py with the standard library. The geometry
uses actual rational polynomials raised to possibly large positive integer
powers. Their distant roots are certified implicitly, without root finding.
The sign and price checks test finite ingredients, not the asymptotic proof.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, pairwise, product
from math import prod
from random import Random


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


def exp_bracket(x, order=30):
    total = term = F(1)
    for j in range(1, order + 1):
        term *= x / j
        total += term
    return total, total + term * x / (order + 1) / (1 - x / (order + 2))


def check_margins():
    bound = F(223, 100)
    require(exp_bracket(F(4, 5))[1] < bound, "exponential bound")
    require(bound * F(426, 100) * F(1011, 1000) < F(39, 4), "disk margin")
    require(exp_bracket(F(3, 10))[0] * (1 - F(101, 400)) > 1, "smooth correction")
    require(exp_bracket(F(1, 5))[0] > F(13, 11), "tail correction")
    require(F(99, 10) - F(10, 99) > F(39, 4), "derivative disk")
    # For D >= 1, log(5/4) >= 1/5. The first extra term is exp(-78D).
    require(2000 * F(1, 5) - 322 == 78 and exp_bracket(F(3))[0] > 12, "Taylor cutoff")
    return bound


def times_linear(coeffs, root):
    output = [F(0)] * (len(coeffs) + 1)
    for j, a in enumerate(coeffs):
        output[j] -= root * a
        output[j + 1] += a
    return output


def evaluate(coeffs, x):
    value = F(0)
    for c in reversed(coeffs):
        value = value * x + c
    return value


def rational_weight(maxima, gap_fraction):
    """Produce W with outer roots, exactly the input maxima, and F=p log W."""
    minima = [x + (y - x) * gap_fraction for x, y in pairwise(maxima)]
    zeros = sorted(minima + [x for x in maxima if abs(x) < 1])
    derivative = [F((-1 if maxima[-1] < 1 else 1), 14 ** (len(zeros) + 2))]
    for x in zeros:
        derivative = times_linear(derivative, x)
    weight = [F(1)] + [a / (j + 1) for j, a in enumerate(derivative)]
    # |W - 1| < 1 on the closed disk gives |z| > 12 for every root.
    require(
        sum(abs(a) * 12**j for j, a in enumerate(weight) if j) < 1,
        ("outer", maxima, weight),
    )
    norm10 = sum(abs(a) * 10**j for j, a in enumerate(weight) if j)
    # |log W - W'(0)w| <= a/(1-a)+10|W'(0)| < 1 on |w|<=10.
    require(norm10 / (1 - norm10) + 10 * abs(weight[1]) < 1, "analytic norm")
    for t in zeros:
        require(evaluate(derivative, t) == 0, ("derivative", t))
    points = sorted(set(zeros + [F(-1), F(1)]))
    for x, y in pairwise(points):
        increasing = evaluate(derivative, (x + y) / 2) > 0
        require(increasing == (y in maxima), ("monotonicity", maxima, x, y))
    return zeros


def select_scales(maxima, zeros, budget):
    """Use rational lower endpoints of certified narrow scale brackets."""
    radii = {}
    upper = {}
    for t in maxima:

        def value(r, t=t):
            factors = (
                (max(abs(t - z), r) if abs(t) == 1 else abs(t - z) + r) for z in zeros
            )
            return budget * r * prod(factors) * F(4, 39) ** len(zeros)

        if value(F(1)) <= 1:
            radii[t] = upper[t] = F(1)
            continue
        hi = F(1)
        while value(hi / 2) > 1:
            hi /= 2
        lo = hi / 2
        for _ in range(24):
            mid = (lo + hi) / 2
            if value(mid) <= 1:
                lo = mid
            else:
                hi = mid
        require(value(lo) <= 1 < value(hi) and (hi - lo) * 10**7 < lo, "bracket")
        radii[t], upper[t] = lo, hi
    ends = [t for t in maxima if abs(t) == 1]
    selected = [t for t in ends if radii[t] < 1]
    centers = [t for t in maxima if abs(t) < 1 and radii[t] < 1]
    early_drop = late_drop = 0
    inside = []
    for t in sorted(centers, key=radii.get):
        if any(abs(t - e) <= F(999, 1000) * radii[e] for e in ends):
            early_drop += 1
        elif any(abs(t - u) <= 100 * radii[t] for u in inside):
            late_drop += 1
        else:
            inside.append(t)
    return radii, upper, sorted(selected + inside), early_drop, late_drop


def check_geometries(counts, margin):
    grid = [F(-1), F(-999, 1000), F(-1, 2), F(0), F(1, 4), F(3, 4), F(1)]
    sets = [p for k in range(1, 5) for p in combinations(grid, k)]
    sets += [
        tuple(map(F, (-1, -1 + F(1, 2**j), 0, F(1, 2**j), 1))) for j in (8, 16, 32, 60)
    ]
    for i, maxima in enumerate(sets):
        fraction = (F(1, 2), F(1, 100), F(99, 100))[i % 3]
        zeros = rational_weight(list(maxima), fraction)
        counts["exact rational outer polynomials"] += 1
        for power in (13, 2**20, 2**77):
            # If Z consists of the roots of W^power then E<=1+m+power.
            # Ehat is a convenient valid upper bound, with m=8.
            budget = 4000 * (9 + power)
            radii, upper, use, early, late = select_scales(maxima, zeros, budget)
            counts["geometry instances"] += 1
            counts["scale-one omissions"] += sum(r == 1 for r in radii.values())
            counts["omissions near an end"] += early
            counts["omissions near another center"] += late
            charges = [u for u in use for _ in range(1 + (abs(u) < 1))]
            for t in use:
                # Evaluate a relaxed version of the derivative price at
                # the upper endpoint. It remains sufficient for this test.
                r = upper[t]
                price = r ** (-(1 + (abs(t) < 1)))
                for u in charges:
                    if u != t:
                        a = max(abs(t - u), r) if abs(t) == 1 else abs(t - u) + r
                        price *= F(39, 4) / a
                require(price <= budget, ("price", maxima, power, t))
                counts["derivative prices"] += 1
                for sign in (-1, 1):
                    x = t + sign * radii[t] / 1000
                    # A uniform bound on the continuous piecewise-convex
                    # majorant follows from the finite list of edges.
                    cap = prod(
                        (F(426, 100) * margin / max(abs(x - u), radii[u] / 1000))
                        for u in charges
                    )
                    require(cap <= 10**18 * budget, ("cap", maxima, power, x))
                    for u in use:
                        if u != t and abs(u) < 1:
                            a = max(abs(t - u), r) if abs(t) == 1 else abs(t - u) + r
                            require(a <= F(1011, 1000) * abs(x - u), "edge separation")
                    counts["clipping edges"] += 1
    for kind in (
        "scale-one omissions",
        "omissions near an end",
        "omissions near another center",
    ):
        require(counts[kind] > 0, ("missing branch", kind))


def green_square(z, w):
    """exp(2 g(z,w)) on the radius-four disk, exactly."""
    x, y = z
    a, b = w
    numerator = (16 - x * a - y * b) ** 2 + (x * b - y * a) ** 2
    return numerator / (16 * ((x - a) ** 2 + (y - b) ** 2))


def check_energy(counts):
    # The probes in this test use a single horizontal line. Thus the
    # exact minimum distance above it is b+height for z=a+i b, a in I.
    rng = Random(76081)
    for n in range(2, 9):
        for case in range(10):
            height = F(1, 2 ** (4 + 3 * case))
            locations = rng.sample(range(-32, 33), n)
            z = [
                (F(x, 32), rng.choice((F(0), height, F(1, 16), F(1, 2))))
                for x in locations
            ]
            d = [y + height for x, y in z]
            rad = [a / (n + 2) ** 8 for a in d]
            pairs = list(combinations(range(n), 2))
            entries = {(i, j): green_square(z[i], z[j]) for i, j in pairs}
            for i, j in pairs:
                require(
                    abs(z[i][0] - z[j][0]) > max(d[i], d[j]) / (n + 2) ** 4, "packing"
                )
            signs = list(product((-1, 1), repeat=n))

            def energy(s, pairs=pairs, entries=entries, d=d, n=n):
                # Exponential of the objective minus the constant diagonal.
                return prod(entries[i, j] ** (s[i] * s[j]) for i, j in pairs) * prod(
                    d[i] ** (2 * s[i]) for i in range(n)
                )

            winner = min(signs, key=energy)
            counts["sign vectors compared"] += len(signs)
            for i in range(n):
                other = d[i] ** 2 * prod(
                    green_square(z[i], z[j]) ** winner[j] for j in range(n) if i != j
                )
                require(other ** winner[i] <= 1, ("one flip", i))
                counts["one-flip inequalities"] += 1
            for x in sorted(set(locations + list(range(-32, 33, 4)))):
                w = (F(x, 32), -height)
                score = prod(green_square(w, z[i]) ** winner[i] for i in range(n))
                # Pointwise majorant from double charges above each root
                # projection. The loose (n+2)^20 absorbs circle diagonals.
                upper = prod(green_square(w, (x0, F(0))) ** 2 for x0, _ in z)
                require(
                    all(
                        (w[0] - x0) ** 2 + (w[1] - y0) ** 2 > rad[i] ** 2
                        for i, (x0, y0) in enumerate(z)
                    ),
                    "probe outside",
                )
                require(
                    F(1, (n + 2) ** 20) <= score <= (n + 2) ** 20 * upper,
                    ("potential", n, case, x),
                )
                counts["potential probes"] += 1


def check_radial(counts):
    # Scalar baselines are logarithms of positive rationals. Test all
    # clipping breakpoints. Between breakpoints the bounds are affine.
    for n in range(1, 9):
        for errors in product((F(1, 4), F(1), F(3)), repeat=n):
            values = sorted(
                (2 ** (j + 2) * a for j, a in enumerate(errors)), reverse=True
            )
            for cut in [F(1)] + values:
                signed = prod(min(v, cut) ** ((-1) ** j) for j, v in enumerate(values))
                require(1 <= signed <= cut, ("clipping", values, cut))
                counts["radial clipping inequalities"] += 1


def main():
    counts = Counter()
    check_geometries(counts, check_margins())
    check_energy(counts)
    check_radial(counts)
    for name, value in counts.items():
        print(f"{value:>7,d}   {name}")
    print("All finite rational checks passed.")


if __name__ == "__main__":
    main()
