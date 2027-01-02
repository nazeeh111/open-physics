"""Independent exact finite sweeps and high-precision endpoint diagnostics."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations_with_replacement as multisets, product
from math import lcm
from random import Random


COUNTS = Counter()


def check(claim, *case):
    if not claim:
        raise ValueError(case)


def numerator(width, mass, scale):
    # For mass measured in units of 1/scale, this is width*scale*E.
    return max(min(j * scale, mass) * (width - j) for j in range(width // 2 + 1))


def grid_formula(width, mass, scale):
    d = min(width // 2, mass // scale)
    first = d * scale * (width - d)
    if d == width // 2:
        return first
    return max(first, mass * (width - d - 1))


def thresholds():
    scale = 16
    for k in range(1, 73):
        old = 0
        for s in range(k * scale + 1):
            value = numerator(k, s, scale)
            check(value == grid_formula(k, s, scale), "floor", k, s)
            check(0 <= value - old <= k, "Lipschitz", k, s)
            check(value * (k + 1) <= numerator(k + 1, s, scale) * k, "width", k, s)
            if s >= (k // 2) * scale:
                check(value == (k * k // 4) * scale, "cap", k, s)
            old = value
            COUNTS["budget grid points"] += 1
    # The lower integer alone would give 4/5. The next integer gives 9/10.
    check(numerator(5, 3, 2) == 9 and 2 * (5 - 1) == 8, "negative rounding control")


def ordered_lists():
    scale = 4
    for k in range(1, 8):
        vectors = [(p, sum(p)) for p in multisets(range(7), k) if p[-1] - p[0] <= scale]
        # Reversing all lists at once has no effect.
        for (p, a), (q, b) in product(vectors, repeat=2):
            s = min(a, b)
            loss = s - sum(min(x, y) for x, y in zip(p, q))
            check(k * loss <= numerator(k, s, scale), "actual", k, p, q)
            signs = [x - y for x, y in zip(p, q)]
            d = sum(x > 0 for x in signs)
            span = max(signs) - min(signs)
            check(k * loss <= d * (k - d) * span, "cut", k, p, q)
            COUNTS["ordered pairs"] += 1
            COUNTS["pairs with unequal sums"] += a != b
    # Oppositely ordered unit lists at width two violate the proposed common-order bound.
    p, q = [1, 0], [0, 1]
    check(2 * (1 - sum(min(x, y) for x, y in zip(p, q))) > numerator(2, 1, 1),
          "negative order control")


def vertices():
    # At each crossing test all pairs of extreme lists, with one integer denominator.
    for k in range(2, 21):
        for r in range(1, k // 2):
            m = Fraction(r * (k - r), k - r - 1)
            scale = m.denominator * lcm(*range(1, k + 1))
            mass = int(m * scale)
            lists = set()
            for a in range(r + 1):
                h = (mass - a * scale) // k
                lists.add((scale + h,) * a + (h,) * (k - a))
                for b in range(r + 1, k + 1):
                    t = (mass - a * scale) // (b - a)
                    lists.add((scale,) * a + (t,) * (b - a) + (0,) * (k - b))
            check(all(sum(x) == mass and x[0] - x[-1] <= scale and x[-1] >= 0 for x in lists),
                  "vertex construction", k, r)
            target = numerator(k, mass, scale)
            best = 0
            for p, q in product(lists, repeat=2):
                d = sum(x - y for x, y in zip(p, q) if x > y)
                best = max(best, k * d)
                COUNTS["extreme pairs at exact transitions"] += 1
            check(best == target, "attainment", k, r, best, target)
            COUNTS["exact transitions"] += 1


def allocations():
    rng = Random(233)
    for _ in range(4000):
        k = rng.randrange(1, 31)
        rows = rng.randrange(1, 15)
        sums = [0] * k
        bound = 0
        for _ in range(rows):
            x = sorted(rng.randrange(-50, 51) for _ in range(k))
            bound = max(bound, x[-1] - x[0])
            sums = [a + b for a, b in zip(sorted(sums, reverse=True), x)]
            check(max(sums) - min(sums) <= bound, "row", sums, x)
            COUNTS["opposite row updates"] += 1
        # Test transfer with signed coordinate errors and perturbed totals.
        scale = 37
        t = rng.randrange(1, 20)
        p = sorted(rng.randrange(scale + 1) for _ in range(k))
        q = sorted(rng.randrange(scale + 1) for _ in range(k))
        u = [a * t + rng.randrange(-5, 6) for a in p]
        v = [a * t + rng.randrange(-5, 6) for a in q]
        e = [max(t*a - x, t*b - y) for a, b, x, y in zip(p, q, u, v)]
        s = min(sum(p), sum(q))
        actual = min(sum(u), sum(v))
        target = max(0, s - 8)
        rhs = (t * numerator(k, target, scale) +
               k * (sum(e) + actual - t*s + t*(s - target)))
        check(k * (actual - sum(min(a, b) for a, b in zip(u, v))) <= rhs, "transfer", k)
        COUNTS["rounded comparisons"] += 1
    for k in range(2, 65):
        for n in range(k, 2*k + 1):
            d, remainder = divmod(n, k)
            for j in range(1, k // 2 + 1):
                unmarked = (k - j) * d + max(0, remainder - j)
                check((k - j) * (n - j) <= k * unmarked, "degrees", n, k, j)
                COUNTS["degree lower bounds"] += 1


def cartesian():
    # The exact rational checks precede approximate real arithmetic.
    F, D = Fraction, Decimal
    def num(x):
        return D(x.numerator) / D(x.denominator)
    with localcontext() as ctx:
        ctx.prec = 155
        values = [0, 1, F(1, 2), F(65, 64), F(1, 2**95), 1 - F(1, 2**95),
                  -10**25, 10**25]
        heights = [0, F(1, 2**58), -F(2, 3), 10**20]
        roots = [(F(x), F(y)) for x, y in product(values, heights)]
        groups = [[r] for r in roots] + [roots, roots[::-1], roots * 3, roots[3:17]]
        for tau in map(D, (4, 9, 40)):
            delta = (-tau).exp()
            for x in map(F, (0, 1, F(1, 2), F(1, 4), F(1, 64), F(63, 64), F(1, 2**100))):
                cache = {}
                for a, b in roots:
                    left, right = a*a+b*b, (1-a)**2+b*b
                    high, low = max(left, right), min(left, right)
                    actual = (x-a)**2+b*b
                    check(high > 0 and (high+low-1)**2 <= 4*high*low, "slope", a, b)
                    check(actual == (1-x)*left + x*right - x*(1-x), "distance", a, b, x)
                    v = -max(num(low/high).sqrt(), delta).ln()
                    cache[a, b] = (num(actual/high).sqrt(), num(1-low/high+1/high),
                                   v if left <= right else D(0), v if right <= left else D(0))
                r = num(min(x, 1-x))
                c = max(D(0), 1 - 2 * (1 + r / delta).ln() / tau)
                for group in groups:
                    prod, y, l, h = D(1), D(0), D(0), D(0)
                    for root in group:
                        g, beta, p, q = cache[root]
                        prod *= g
                        y += beta
                        l += p
                        h += q
                    bound = (-y*r/4 - min(l, h)*c).exp()
                    check(prod <= bound + D("1e-130"), "decay", tau, x, group[0])
                    COUNTS["Cartesian products at 155 digits"] += 1
                    COUNTS["products containing a zero"] += prod == 0


if __name__ == "__main__":
    for test in (thresholds, ordered_lists, vertices, allocations, cartesian):
        test()
    for name, count in sorted(COUNTS.items()):
        print(name, count)
    print("Independent finite and Cartesian checks passed")
