"""Exhaustive small-instance reference for equal-degree slot allocations.

No solver or verifier imports. All polynomial coefficients, continuous norm
bounds, costs and logarithm bounds are rational. Time and memory grow rapidly
with k and q. This module is intended for small, trusted test instances.
"""

from collections import Counter
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import pairwise, product
from math import comb, factorial, lcm, prod


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rational(x):
    require(type(x) in (str, int, Q), "use a rational number")
    return Q(x)


def read_sites(problem):
    squared = "quadratics" in problem
    name = "quadratics" if squared else "sites"
    require(set(problem) - {"radius"} == {"k", "q", name}, "unexpected fields")
    entries = problem[name]
    require(1 <= len(entries) <= 3, "expected one to three sites")
    sites, totals = [], []
    for entry in entries:
        require(len(entry) in (2, 3), "expected [a,m] or [a,b,m]")
        a = rational(entry[0])
        b = rational(entry[1]) if len(entry) == 3 else Q(0)
        height = b if squared else b**2
        require(height >= 0, "negative squared height")
        require(type(entry[-1]) is int and entry[-1] > 0, "bad multiplicity")
        sites.append((a, height))
        totals.append(entry[-1])
    require(len(set(sites)) == len(sites), "merge sites with equal squared distances")
    return tuple(sites), tuple(totals)


def tables(totals, k, q, radius):
    """Yield each feasible multiset of rows once in lexicographic order."""
    choices = tuple(
        row
        for row in product(*(range(min(q, m) + 1) for m in totals))
        if sum(row) == q
        and all(abs(k * x - m) <= k * radius for x, m in zip(row, totals, strict=True))
    )
    indices = {row: i for i, row in enumerate(choices)}

    def fill(left, count, start):
        if count == 1:
            if indices.get(left, -1) >= start:
                yield (left,)
            return
        for index in range(start, len(choices)):
            row = choices[index]
            rest = tuple(m - x for m, x in zip(left, row, strict=True))
            if min(rest) < 0:
                continue
            for tail in fill(rest, count - 1, index):
                yield (row, *tail)

    yield from fill(totals, k, 0)


def labeled(table):
    """Distinguish slots, keeping copies at a single site indistinguishable."""
    return factorial(len(table)) // prod(factorial(t) for t in Counter(table).values())


def expand(sites, row):
    """Power coefficients of the squared product on x=2t-1 and its denominator."""
    poly, den = [1], 1
    for (a, height), m in zip(sites, row, strict=True):
        quadratic = ((1 + a) ** 2 + height, -4 * (1 + a), Q(4))
        scale = lcm(*(x.denominator for x in quadratic))
        c, b, d = (int(x * scale) for x in quadratic)
        for _ in range(m):
            result = [0] * (len(poly) + 2)
            for i, value in enumerate(poly):
                result[i] += value * c
                result[i + 1] += value * b
                result[i + 2] += value * d
            poly = result
            den *= scale
    return poly, den


def controls(poly, den):
    """Convert the expanded polynomial to Bernstein controls with a shared scale."""
    d = len(poly) - 1
    binomial = [comb(d, i) for i in range(d + 1)]
    common = lcm(*binomial)
    terms = [a * (common // b) for a, b in zip(poly, binomial, strict=True)]
    values = [sum(comb(i, j) * terms[j] for j in range(i + 1)) for i in range(d + 1)]
    return values, den * common


def halves(values):
    """de Casteljau subdivision. The child denominator grows by 2**degree."""
    left, right = [], []
    while values:
        remaining = len(values) - 1
        left.append(values[0] << remaining)
        right.append(values[-1] << remaining)
        values = [a + b for a, b in pairwise(values)]
    return left, right[::-1]


def maximum(poly, den, bits):
    """Enclose a nonzero nonnegative polynomial's maximum on the unit interval."""
    initial, scale = controls(poly, den)
    best = Q(max(initial[0], initial[-1]), scale)
    heap = [(-Q(max(initial), scale), scale, initial)]
    while heap:
        negative, scale, values = heappop(heap)
        top = -negative
        if (top - best) * (1 << bits) <= best:
            return best, max(top, best)
        left, right = halves(values)
        scale <<= len(poly) - 1
        best = max(best, Q(left[-1], scale))
        for child in (left, right):
            bound = Q(max(child), scale)
            if bound > best:
                heappush(heap, (-bound, scale, child))
    return best, best


def squared_norm(sites, row, bits):
    """Use a rational interior candidate to settle two-real-site ties exactly."""
    poly, den = expand(sites, row)
    lo, hi = maximum(poly, den, bits)
    live = [(a, h, n) for (a, h), n in zip(sites, row, strict=True) if n]
    if lo != hi and len(live) == 2 and all(h == 0 for _, h, _ in live):
        (a, _, u), (b, _, v) = live
        critical = (u * b + v * a) / (u + v)
        points = [Q(-1), Q(1)]
        if -1 < critical < 1:
            points.append(critical)
        value = max((x - a) ** (2 * u) * (x - b) ** (2 * v) for x in points)
        require(lo <= value <= hi, "two-site evaluation outside Bernstein bounds")
        return value, value
    return lo, hi


def shape(sites, row):
    """Equal shapes, including reflection x -> -x, have identical norms."""
    direct = sorted((a, h, n) for (a, h), n in zip(sites, row, strict=True) if n)
    reverse = sorted((-a, h, n) for a, h, n in direct)
    return tuple(min(direct, reverse))


def product_bounds(rows, costs):
    return prod(costs[u][0] for u in rows), prod(costs[u][1] for u in rows)


def signature(rows, costs, shapes):
    known = Q(1)
    unknown = Counter()
    for row in rows:
        lo, hi = costs[row]
        if lo == hi:
            known *= lo
        else:
            unknown[shapes[row]] += 1
    return known, unknown


def mantissa(w, bits):
    """Integer endpoints for 2**bits * ln(w), using -ln(1-z), z=1-1/w.

    Each nonnegative power is low by <4 scaled units, since z <= 1/2
    and the next error is at most half the previous error plus two.
    Allow one more unit per division and one for the entire series tail.
    """
    require(1 <= w <= 2, "log mantissa outside [1,2]")
    if w == 1:
        return 0, 0
    n, d = w.numerator, w.denominator
    v = base = ((n - d) << bits) // n
    lo = 0
    for k in range(1, bits + 1):
        lo += v // k
        v = (v * base) >> bits
    return lo, lo + 5 * bits + 1


def log_interval(pair, bits):
    """Rational bounds for half of the natural log of a positive interval."""
    lo, hi = pair
    require(0 < lo <= hi, "positive interval required")
    log_two = mantissa(Q(2), bits)

    def bound(x, side):
        power = x.numerator.bit_length() - x.denominator.bit_length()
        reduced = x / Q(2) ** power
        if reduced < 1:
            reduced *= 2
            power -= 1
        value = (
            mantissa(reduced, bits)[side] + power * log_two[side if power >= 0 else 1 - side]
        )
        return Q(value, 1 << (bits + 1))

    return bound(lo, 0), bound(hi, 1)


class Oracle:
    """Enumerate all tables and bound their squared costs, independent of any choice."""

    def __init__(self, problem, bits=112):
        self.sites, self.totals = read_sites(problem)
        self.k, self.q = problem["k"], problem["q"]
        require(type(self.k) is int and self.k >= 2, "bad slot count")
        require(type(self.q) is int and self.q >= 1, "bad slot degree")
        require(type(bits) is int and bits > 0, "bad precision")
        require(sum(self.totals) == self.k * self.q, "inventory must fill the slots")
        radius = rational(problem.get("radius", self.q))
        require(radius >= 0, "negative radius")
        self.bits = bits
        groups = list(tables(self.totals, self.k, self.q, radius))
        require(groups, "no feasible count table")
        self.labeled_tables = sum(map(labeled, groups))
        rows = {u for group in groups for u in group}
        self.costs = {u: squared_norm(self.sites, u, bits) for u in rows}
        self.shapes = {u: shape(self.sites, u) for u in rows}
        self.full = squared_norm(self.sites, self.totals, bits)
        self.products = {group: product_bounds(group, self.costs) for group in groups}
        require(len(self.products) == len(groups), "duplicate count table")
        low = min(v[0] for v in self.products.values())
        high = min(v[1] for v in self.products.values())
        self.minimum = self.ratio((low, high))
        if self.minimum[0] == 1 and any(self.common_peak(g) for g in groups):
            self.minimum = Q(1), Q(1)

    def ratio(self, pair):
        """Divide the product by the full squared norm, using K >= 1."""
        lo, hi = pair
        lower = max(Q(1), lo / self.full[1])
        upper = hi / self.full[0]
        require(lower <= upper, "inconsistent norm ratio")
        return lower, upper

    def common_peak(self, group):
        """Prove equality in submultiplicativity by powers or a common endpoint."""
        if len(set(group)) == 1:
            return True

        def at(row, end):
            return prod(
                ((end - a) ** 2 + h) ** n for (a, h), n in zip(self.sites, row, strict=True)
            )

        for end in (-1, 1):
            if all(at(row, end) == self.costs[row][1] for row in group):
                return True
        return False

    def audit(self, rows):
        """Compare the chosen multiset against every competitor.

        Bounds are inclusive for K squared. An unresolved tie never passes as
        a proof. The 'better' witness, when present, is an actual cheaper table.
        """
        rows = tuple(tuple(u) for u in rows)
        require(all(type(x) is int for row in rows for x in row), "noninteger count")
        group = tuple(sorted(rows))
        require(group in self.products, "infeasible chosen table")
        target = self.products[group]
        chosen = self.ratio(target)
        if self.common_peak(group):
            chosen = Q(1), Q(1)
        known, unknown = signature(group, self.costs, self.shapes)
        unresolved = 0
        better = None
        ties = 0
        # Compare numerators before division by the shared full norm.
        for candidate, (lo, hi) in self.products.items():
            if candidate == group or target[1] <= lo or chosen[1] == 1:
                continue
            if hi < target[0]:
                better = candidate
                break
            # Equal products of unknown positive maxima cancel exactly.
            other, factors = signature(candidate, self.costs, self.shapes)
            if factors != unknown:
                unresolved += 1
            elif other < known:
                better = candidate
                break
            elif other == known:
                ties += 1
        exact = better is None and not unresolved
        if exact:
            require(
                max(chosen[0], self.minimum[0]) <= min(chosen[1], self.minimum[1]),
                "inconsistent optimum",
            )
        return {
            "tables": len(self.products),
            "labeled_tables": self.labeled_tables,
            "chosen": chosen,
            "minimum": self.minimum,
            "exact": exact,
            "canceled_ties": ties,
            "unresolved": unresolved,
            "better": better,
        }
