"""Exercise the audit against a separate Taylor-bound enumeration."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, factorial, lcm, prod
from random import Random

from exhaust import audit, critical_values, maximum, roots


def check(ok, issue):
    if not ok:
        raise ArithmeticError(issue)


def support(problem):
    return tuple(
        (Q(site[0]), Q(site[1]) if len(site) == 3 else Q(0)) for site in problem["sites"]
    )


def reference_tables(p):
    # Sequentially distribute each site into labeled slots. This uses
    # neither a pivot column nor a choice of canonical order.
    k, q = p["k"], p["q"]
    options = [combinations_with_replacement(range(k), site[-1]) for site in p["sites"]]
    for slots in product(*options):
        rows = tuple(tuple(s.count(j) for s in slots) for j in range(k))
        if max(map(sum, rows)) > q:
            continue
        if "degrees" in p and list(map(sum, rows)) != p["degrees"]:
            continue
        yield rows


def taylor(p, bits=87):
    """Independent reference with integer points, using monomial Taylor bounds.

    Each row of degree d uses denominator scale**(2*d), so all products
    and the target have one common denominator.
    """
    sites = support(p)
    scale = lcm(*(u.denominator for z in sites for u in z)) << (bits + 24)
    coords = [(int(x * scale), int(y * scale)) for x, y in sites]

    @cache
    def value(row):
        roots = [z for z, m in zip(coords, row) for _ in range(m)]

        def evaluate(x):
            return prod((x - a) ** 2 + b * b for a, b in roots)

        low = max(evaluate(scale), evaluate(-scale))
        high = 0
        # Direct integer function values at the left, center and right
        # bound curvature terms from a separate product expansion.
        stack = [(0, scale)]
        while stack:
            center, h = stack.pop()
            coeff = [1]
            for a, b in roots:
                u = center - a
                d, e, f = u * u + b * b, 2 * u * h, h * h
                vec = [0] * (len(coeff) + 2)
                for j, v in enumerate(coeff):
                    vec[j] += v * d
                    vec[j + 1] += v * e
                    vec[j + 2] += v * f
                coeff = vec
            left = sum(coeff[::2]) - sum(coeff[1::2])
            right = sum(coeff)
            low = max(low, left, coeff[0], right)
            bound = sum(map(abs, coeff))
            if (bound - low) << bits <= low:
                high = max(high, bound)
            else:
                check(h % 2 == 0, "Taylor grid exhausted")
                h //= 2
                if left > right:
                    stack.extend([(center + h, h), (center - h, h)])
                else:
                    stack.extend([(center - h, h), (center + h, h)])
        return low, max(low, high)

    m = tuple(s[-1] for s in p["sites"])
    low, high = value(m)

    def ratio(rows):
        a, b = map(prod, zip(*(value(tuple(row)) for row in rows)))
        return max(Q(1), Q(a, high)), Q(b, low)

    return ratio


def reference_test(p):
    ratio = taylor(p)
    tables = {}
    n = 0
    for rows in reference_tables(p):
        n += 1
        key = tuple(sorted(rows))
        if key not in tables:
            tables[key] = rows, ratio(rows)
    check(n > 0, ("empty reference", p))
    opt_l = min(values[0] for _, values in tables.values())
    opt_h = min(values[1] for _, values in tables.values())
    best = min(tables.values(), key=lambda pair: pair[1][1])[0]
    worst = max(tables.values(), key=lambda pair: pair[1][0])[0]
    proven = 0
    for rows in {best, worst}:
        data = audit(p, list(map(list, rows)))
        check(
            data["tables"] == len(tables) and data["labeled_tables"] == n,
            ("table counts", p, n, data),
        )
        winner = tuple(map(tuple, data["witness"]))
        check(tuple(sorted(winner)) in tables, ("witness not feasible", p, winner))
        if "degrees" in p:
            check(list(map(sum, winner)) == p["degrees"], "wrong ordered witness")
        chosen = ratio(rows)
        for field, (l, h) in (("chosen", chosen), ("minimum", (opt_l, opt_h))):
            x, y = data[field]
            check(
                type(x) is Q and type(y) is Q and 1 <= x <= y and (y - x) * (1 << 52) <= x,
                "bound shape",
            )
            check(x <= h and y >= l, ("disjoint bounds", p, rows, field, data, l, h))
        check(ratio(winner)[0] <= data["minimum"][1], ("witness upper", p, data))
        if data["better"] is not None:
            other = tuple(map(tuple, data["better"]))
            check(tuple(sorted(other)) in tables, ("invalid improvement", p, data))
            if "degrees" in p:
                check(list(map(sum, other)) == p["degrees"], "wrong improvement order")
            check(
                not data["exact"] and ratio(other)[0] < chosen[1],
                ("false improvement", p, data),
            )
        elif data["chosen"][0] > data["minimum"][1]:
            raise ArithmeticError(("missing improvement", p, data))
        if data["exact"]:
            proven += 1
            check(
                chosen[0] <= opt_h and data["chosen"] == data["minimum"],
                ("false optimality", p, rows),
            )
        if data["chosen_unit"]:
            check(chosen[0] == 1 and data["chosen"] == (1, 1), "false chosen unit")
        if data["minimum_unit"]:
            check(opt_l == 1 and data["minimum"] == (1, 1), "false minimum unit")
    return n, len(tables), proven


def critical_checks(trials):
    """Design integer polynomials whose stationary points are known a priori."""
    rng = Random(832)
    for _ in range(trials):
        points = [Q(rng.randint(-3, 11), rng.randint(1, 12)) for _ in range(rng.randint(1, 9))]
        points.append(points[0])  # a repeated critical point
        d = [1]
        for r in points:
            a, b = r.numerator, r.denominator
            d = [b * x - a * y for x, y in zip([0] + d, d + [0])]
        z = lcm(*range(1, len(d) + 1))
        p = [rng.randint(-7, 7)] + [x * (z // i) for i, x in enumerate(d, 1)]

        def value(poly, t):
            return sum(u * t**j for j, u in enumerate(poly))

        expected = {value(p, t) for t in (Q(0), Q(1), *points)}
        actual = critical_values(p)
        check(
            len(actual) == len(expected) + 1 and actual[-1] != 0, "critical polynomial degree"
        )
        check(all(not value(actual, y) for y in expected), "critical polynomial roots")
        interior = sorted({t for t in points if 0 < t < 1})
        found = sorted(roots(d, 36))
        check(
            len(found) == len(interior)
            and all(a <= x <= b for x, (a, b) in zip(interior, found)),
            "root intervals",
        )
    print(trials, "critical-value and root-set checks with repeated stationary points")


def known_maxima():
    """Check exact integer Bernstein controls against two closed forms."""
    for d in (4, 8, 24, 48):
        # 1+T_d(2t-1) has d/2+1 equal maxima on [0,1].
        controls = tuple(
            comb(d, i) + (-1) ** (d - i) * comb(2 * d, 2 * i) for i in range(d + 1)
        )
        # t(1-t)^(d-1) has a single maximum at 1/d.
        tilted = tuple(int(i == 1) for i in range(d + 1))
        for poly, answer, bits in (
            (controls, Q(2), 16),
            (tilted, Q((d - 1) ** (d - 1), d**d), 154),
        ):
            l, h = maximum(poly, bits)
            check(l <= answer <= h and (h - l) * (1 << bits) <= l, ("known maximum", d, answer))
    print("Oscillatory and asymmetric norm checks passed through degree 48")


def examples():
    # A direct rational stress value and the much worse grouped assignment.
    p = {"k": 4, "q": 2, "sites": [["-19/35", 2], ["1/5", 6]]}
    chosen = [[1, 1], [1, 1], [0, 2], [0, 2]]
    r = audit(p, chosen)
    check(r["chosen"] == r["minimum"] == (Q(6561, 256),) * 2 and r["exact"], "endpoint optimum")
    r = audit(p, [[2, 0], [0, 2], [0, 2], [0, 2]])
    check(r["tables"] == 2 and r["labeled_tables"] == 10 and not r["exact"], "bad split")
    check(r["chosen"] == (Q(531441, 4096),) * 2, "endpoint grouped price")

    # A rational tie. The two numerator norm products are both 33/4.
    p = {"k": 2, "q": 2, "sites": [[-4, 1], ["-1/4", 1], ["-1/10", 1], [1, 1]]}
    for rows in ([[1, 0, 1, 0], [0, 1, 0, 1]], [[1, 0, 0, 1], [0, 1, 1, 0]]):
        r = audit(p, rows)
        check(r["exact"] and r["chosen"] == (Q(55, 27) ** 2,) * 2, "equal rational products")

    # Relative width 2^-8 is enough to decide the numerator exactly
    # although all three quotient enclosures overlap.
    a, eta = Q(9, 10), Q(1, 10**61)
    p = {"k": 2, "q": 2, "sites": [[str(x), 1] for x in (-a, a, a + eta, a + 2 * eta)]}
    for i in (1, 2, 3):
        u = [1] + [int(i == j) for j in (1, 2, 3)]
        r = audit(p, [u, [1 - t for t in u]], 8)
        check(r["exact"] == (i == 1) and (r["better"] is None) == (i == 1), "near tie")
        if i != 1:
            pair = next(row for row in r["better"] if row[0])
            check(pair.index(1, 1) < i and r["chosen"][0] <= r["minimum"][1], "strict gain")

    # Two symmetric maxima at +/-1/sqrt(3). A complex conjugate pair
    # can be entered in separate columns or pooled by its modulus.
    p = {
        "k": 2,
        "q": 6,
        "degrees": [3, 6],
        "sites": [[0, 1], [1, 2], [-1, 2], [0, -1, 2], [0, 1, 2]],
    }
    rows = [[1, 1, 1, 0, 0], [0, 1, 1, 2, 2]]
    r = audit(p, rows)
    check(r["exact"] and r["chosen_unit"], "symmetric peaks")
    p["sites"][3:] = [[0, 1, 4]]
    merged = audit(p, [[1, 1, 1, 0], [0, 1, 1, 4]])
    check(merged["chosen"] == r["chosen"] == (1, 1), "conjugate pooling")

    # Shift both pairs of tied peaks. They are no longer related by
    # reflection in the midpoint of the domain.
    p["sites"] = [["1/12", 1], ["13/12", 2], ["-11/12", 2], ["1/12", 1, 4]]
    moved = audit(p, [[1, 1, 1, 0], [0, 1, 1, 4]])
    check(moved["chosen_unit"] and moved["exact"], "shifted equal critical values")

    # Different cubic amplitudes with the same irrational peak inside
    # (-1,0). Their derivatives are both 3*x**2-x-1.
    p = {
        "k": 2,
        "q": 3,
        "sites": [[x, 1] for x in (-1, "1/2", 1, "-38/39", "16/39", "83/78")],
    }
    rows = [[1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 1, 1]]
    r = audit(p, rows)
    check(r["chosen_unit"] and r["minimum_unit"] and r["exact"], "irrational stationary point")
    other = audit(p, [[1, 1, 0, 1, 0, 0], [0, 0, 1, 0, 1, 1]])
    check(not other["exact"] and other["minimum"] == (1, 1), "alternative unit choice")
    # Repetition raises the row degree beyond the optional critical-value
    # polynomial test. The independent localization test still applies.
    cubed = {"k": 2, "q": 9, "sites": [[a, 3] for a, _ in p["sites"]]}
    elevated = audit(cubed, [[3 * x for x in row] for row in rows])
    check(elevated["chosen_unit"] and elevated["exact"], "degree-nine rows")
    # A minute displacement destroys their common maximum.
    p["sites"][3][0] = str(Q(-38, 39) + Q(1, 10**47))
    r = audit(p, rows)
    check(not r["chosen_unit"] and r["chosen"][1] > 1, "an unresolved near equality")

    # A degree below the total cap. Several placements of the empty row
    # are feasible only in the unrestricted version.
    p = {"k": 3, "q": 5, "sites": [[0, 2], [1, 2], [-1, 2]]}
    rows = [[0, 0, 0], [1, 1, 1], [1, 1, 1]]
    r = audit(p, rows)
    check((r["tables"], r["labeled_tables"]) == (39, 213), "slack")
    p["degrees"] = [0, 3, 3]
    r = audit(p, rows)
    check((r["tables"], r["labeled_tables"]) == (4, 7), "zero degree")
    check(r["chosen_unit"] and r["exact"], "proportional rows")
    print("Rational comparisons, unit witnesses, conjugates, empty slots and near ties passed")


def random_trials(size):
    rng = Random(121)
    counts = [0, 0, 0]
    for i in range(size):
        k, q = rng.choice([(2, 4), (3, 3), (4, 2), (5, 2), (3, 2)])
        n = rng.randint(1, min(7, k * q))
        r = rng.randint(1, min(n, 5))
        m = [1] * r
        for j in range(n - r):
            m[rng.randrange(r)] += 1
        coords = rng.sample(range(-16, 17), r)
        sites = []
        for a, v in zip(coords, m):
            s = [str(Q(a, 11))]
            if i % 3 == 1 or (i % 3 == 2 and v % 2):
                s.append(str(Q(rng.randint(-6, 6), 9)))
            sites.append(s + [v])
        p = {"k": k, "q": q, "sites": sites}
        if i % 2:
            p["degrees"] = [0] * k
            for _ in range(n):
                options = [j for j, x in enumerate(p["degrees"]) if x < q]
                p["degrees"][rng.choice(options)] += 1
        result = reference_test(p)
        counts = [a + b for a, b in zip(counts, result)]
    print(
        size,
        "random inputs,",
        counts[0],
        "labeled count matrices,",
        counts[1],
        "orbits,",
        counts[2],
        "certified choices",
    )


def negative():
    original = {"k": 3, "q": 2, "degrees": [0, 2, 1], "sites": [[0, 1], [1, -1, 2]]}
    rows = [[0, 0], [0, 2], [1, 0]]
    audit(original, rows)
    tests = []
    for data in (
        {"k": 1},
        {"k": True},
        {"q": 0},
        {"q": False},
        {"degrees": [2, 0, 1]},
        {"degrees": [-1, 2, 2]},
        {"degrees": [0, 1, 1]},
        {"degrees": [0, True, 2]},
        {"sites": []},
        {"sites": [["1/0", 3]]},
        {"sites": [[1.5, 1], [1, 2]]},
        {"sites": [[0, 1], [1, "1e300", 2]]},
        {"sites": [[0, 1], [1, 1.0, 2]]},
        {"sites": [[0, 1], [1, 0]]},
        {"sites": [[0, 1], [1, 2, 3, 4]]},
        {"extra": 0},
        {"sites": [[1, 25]]},
        {"k": 99},
    ):
        tests.append((original | data, rows, 52))
    for changed in (
        rows[1:],
        [[0, 0], [0, 2], [0, 1]],
        [[0, 0], [0, 2], [True, 0]],
        [[0, 0], [0, 2], [1, -1]],
        [[0, 0], [0, 2], [1]],
        [[1, 0], [0, 2], [0, 0]],
    ):
        tests.append((original, changed, 52))
    for b in (7, 257, True):
        tests.append((original, rows, b))
    snapshot = deepcopy(tests)
    for p, r, b in tests:
        try:
            audit(p, r, b)
        except ValueError:
            continue
        raise ArithmeticError(("accepted mutation", p, r, b))
    check(snapshot == tests, "mutated input")
    print(
        "Rejected",
        len(tests),
        "malformed inputs, incompatible rows or out-of-range workloads",
    )


def distinct_count(n, k, q):
    # Count label partitions by n_i blocks of size i.
    labeled = unordered = 0
    for multiplicities in product(range(k + 1), repeat=q):
        used = sum(multiplicities)
        if used > k or sum(i * x for i, x in enumerate(multiplicities, 1)) != n:
            continue
        divisor = prod(
            factorial(i) ** x * factorial(x) for i, x in enumerate(multiplicities, 1)
        )
        ways = factorial(n) // divisor
        unordered += ways
        labeled += ways * factorial(k) // factorial(k - used)
    return unordered, labeled


def occupancy():
    """Test all multiplicity patterns through eight roots and four slots."""

    def parts(n, minimum=1):
        if not n:
            yield ()
        for first in range(minimum, n + 1):
            for tail in parts(n - first, first):
                yield (first,) + tail

    def match(p, rows, unordered, labeled):
        r = audit(p, rows, 8)
        check((r["tables"], r["labeled_tables"]) == (unordered, labeled), ("counts", p, r))
        # Every root in this family peaks at the left endpoint.
        check(r["exact"] and r["chosen_unit"], ("left endpoint", p, r))

    total = free = specified = 0
    for n in range(1, 9):
        for m in parts(n):
            sites = [[str(Q(i + 1, len(m) + 1)), c] for i, c in enumerate(m)]
            for k in range(2, 5):
                p = {"k": k, "q": n, "sites": sites}
                labels = Counter()
                orbits = defaultdict(set)
                witness = {}
                for rows in reference_tables(p):
                    d = tuple(sorted(map(sum, rows)))
                    labels[d] += 1
                    orbits[d].add(tuple(sorted(rows)))
                    witness[d] = rows
                    total += 1
                for d, rows in witness.items():
                    orders = factorial(k) // prod(factorial(x) for x in Counter(d).values())
                    fixed = p | {"q": max(d), "degrees": list(map(sum, rows))}
                    check(labels[d] % orders == 0, "degree permutation orbit")
                    match(fixed, rows, len(orbits[d]), labels[d] // orders)
                    specified += 1
                for q in {max(d) for d in labels}:
                    feasible = [d for d in labels if max(d) <= q]
                    match(
                        p | {"q": q},
                        witness[feasible[0]],
                        sum(len(orbits[d]) for d in feasible),
                        sum(labels[d] for d in feasible),
                    )
                    free += 1
    print(total, "labeled matrices,", free, "cap tests,", specified, "degree prescriptions")


def stress():
    p = {
        "k": 5,
        "q": 4,
        "sites": [[str(Q(2 * i - 15, 16)), int(i % 3 == 0), 1] for i in range(16)],
    }
    rows = [[int(i % 5 == j) for i in range(16)] for j in range(5)]
    r = audit(p, rows)
    check((r["tables"], r["labeled_tables"]) == distinct_count(16, 5, 4), "large slack count")
    print("Sixteen distinct roots,", r["tables"], "tables,", r["transitions"], "transitions")
    p.update(k=2, q=8, degrees=[8, 8])
    rows = [[int(i % 2 == j) for i in range(16)] for j in range(2)]
    r = audit(p, rows)
    check(r["labeled_tables"] == 2 * r["tables"] == comb(16, 8), "large distinct count")
    print("Two slots of eight,", r["row_norms"], "norm enclosures")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--stress", action="store_true")
    args = parser.parse_args()
    examples()
    critical_checks(150 if args.stress else 12)
    negative()
    random_trials(180 if args.stress else 24)
    if args.stress:
        known_maxima()
        stress()
        occupancy()
    print("Independent comparisons passed.")


if __name__ == "__main__":
    main()
