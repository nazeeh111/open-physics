"""Exact arithmetic for the best one-quota lower bound over all probe pairs.

An interval (a,b,d) is [a/d,b/d]. A square (a,b,c,e,d) is its product
with [c/d,e/d]. Every site has been scaled by a fixed positive integer,
which cancels between the numerator and denominator of Lambda squared.
"""

from collections import namedtuple
from fractions import Fraction as F
from functools import lru_cache
from math import lcm, prod

FULL = (-1, 1, 1)
SQUARE = (-1, 1, -1, 1, 1)
Site = namedtuple("Site", "d a b count")


def need(ok, message):
    if not ok:
        raise ValueError(message)


def integer(v, lo, hi):
    need(type(v) is int and lo <= v <= hi, "integer outside range")
    return v


def rational(v):
    need(type(v) in (str, int), "integers or quoted rationals required")
    return F(v)


def parse(doc):
    need(type(doc) is dict and set(doc) == {"k", "types"}, "input fields")
    integer(doc["k"], 2, 2)
    need(type(doc["types"]) is list and doc["types"], "root types")
    sites = []
    seen = set()
    for triple in doc["types"]:
        need(type(triple) is list and len(triple) == 3, "each site needs [a,h,count]")
        a, h = map(rational, triple[:2])
        need(h >= 0 and (a, h) not in seen, "negative height or duplicate site")
        seen.add((a, h))
        d = lcm(a.denominator, h.denominator)
        sites.append(Site(d, int(a * d), int(h * d * d), integer(triple[2], 1, 1000000)))
    integer(sum(z.count for z in sites), 2, 1000000)
    return tuple(sites)


def halves(interval):
    a, b, d = interval
    return (2 * a, a + b, 2 * d), (a + b, 2 * b, 2 * d)


def quarters(square):
    a, b, c, e, d = square
    return tuple(
        (l, r, u, v, 2 * d) for l, r, _ in halves((a, b, d)) for u, v, _ in halves((c, e, d))
    )


def mass(vec, counts):
    return prod(t**k for t, k in zip(vec, counts, strict=True) if k)


def peaktop(left, right, counts):
    """Upper bound for a single row on an interval.

    Take secants of the convex quadratics. Tangency of log at a positive
    endpoint certifies some endpoint maxima exactly. For a tangent at the
    midpoint with worst correction v < 1, use exp(v) <= 1/(1-v).
    """
    parts = [(a, b, k) for a, b, k in zip(left, right, counts, strict=True) if k]
    if not parts:
        return 1
    if all(a >= b for a, b, k in parts):
        return mass(left, counts)
    if all(a <= b for a, b, k in parts):
        return mass(right, counts)
    if all(a for a, b, k in parts) and sum(F(k * (b - a), a) for a, b, k in parts) <= 0:
        return mass(left, counts)
    if all(b for a, b, k in parts) and sum(F(k * (a - b), b) for a, b, k in parts) <= 0:
        return mass(right, counts)
    direct = prod(max(a, b) ** k for a, b, k in parts)
    v = abs(sum(F(k * (b - a), a + b) for a, b, k in parts))
    if v >= 1:
        return direct
    mid = prod((a + b) ** k for a, b, k in parts)
    return min(direct, F(mid, 1 << sum(counts)) / (1 - v))


def rank_indices(order, counts, m):
    """Keep all endpoints of constant-slope runs, without expanding counts."""
    if m <= max(64, 4 * len(order)):
        return range(1, m + 1)
    ids = {1, m}
    end = 0
    for i in order:
        end += counts[i]
        for j in (end + 1, end - m, end // 2 + 1, (end - 1) // 2 + 1):
            if 1 < j < m:
                ids.add(j)
    return sorted(ids)


def rows(order, counts, m):
    """Choose positions 1..j-1 and 2j..m+j in one-based numbering."""
    for j in rank_indices(order, counts, m):
        row = [0] * len(order)
        l = 0
        for i in order:
            h = l + counts[i]
            row[i] = max(0, min(h, j - 1) - l) + max(0, min(h, m + j) - max(l, 2 * j - 1))
            l = h
        yield j, tuple(row)


def ascending(a, b):
    """Positive denominators except possibly at a center crossing a real zero."""
    return sorted(range(len(a)), key=lambda i: (not b[i], F(a[i], b[i]) if b[i] else 0))


def prefix(order, counts, j):
    """Return None for a boundary inside a repeated site."""
    left = 2 * j - 1
    for t, i in enumerate(order, 1):
        left -= counts[i]
        if left <= 0:
            return sorted(order[:t]) if left == 0 else None
    raise ArithmeticError("invalid prefix")


class Domain:
    def __init__(self, doc):
        self.sites = parse(doc)
        self.counts = tuple(z.count for z in self.sites)
        self.n = sum(self.counts)
        self.m = self.n // 2
        self.values = lru_cache(maxsize=4096)(self._values)

    def _values(self, x, d):
        return tuple((r * x - a * d) ** 2 + b * d * d for r, a, b, _ in self.sites)

    def point(self, t):
        q = self.values(t.numerator, t.denominator)
        return F(mass(q, self.counts), t.denominator ** (2 * self.n))

    def other(self, row):
        return tuple(c - u for c, u in zip(self.counts, row, strict=True))

    def whole(self, interval):
        a, b, d = interval
        return F(peaktop(self.values(a, d), self.values(b, d), self.counts), d ** (2 * self.n))

    def zero_free(self, x):
        return all(self.values(x.numerator, x.denominator))

    def candidates(self, a, b):
        order = ascending(a, b)
        for j, row in rows(order, self.counts, self.m):
            yield mass(a, row) * mass(b, self.other(row)), j, order

    def slopes(self, left, right, d):
        """Rational enclosure of each (log Q_i)' divided by a common d."""
        pairs = []
        for r, a, b, _ in self.sites:
            u, v = r * left - a * d, r * right - a * d
            low = 0 if u <= 0 <= v else min(u * u, v * v)
            high = max(u * u, v * v)
            h = b * d * d
            if low + h == 0:
                return None
            x, y = F(2 * r * u, u * u + h), F(2 * r * v, v * v + h)
            if low >= h or high <= h:
                pairs.append((min(x, y), max(x, y)))
            else:
                pairs.append(
                    (
                        F(2 * r * u, (low if u <= 0 else high) + h),
                        F(2 * r * v, (high if v <= 0 else low) + h),
                    )
                )
        return pairs

    def centered(self, square):
        """Return True only if every quota is bounded by H on the square."""
        a, b, c, e, d = square
        bounds = self.slopes(min(a, c), max(b, e), d)
        if bounds is None:
            return False

        def nonpositive(ranges):
            lower = sum(k * l for k, (l, h) in zip(self.counts, ranges, strict=True))
            sup = [
                h - (lower + k * (h - l)) / self.n
                for k, (l, h) in zip(self.counts, ranges, strict=True)
            ]
            order = sorted(range(len(sup)), key=sup.__getitem__)
            return all(
                sum(s * t for s, t in zip(sup, u, strict=True)) <= 0
                for _, u in rows(order, self.counts, self.m)
            )

        if b > c and not nonpositive(bounds):
            return False
        return a >= e or nonpositive([(-h, -l) for l, h in bounds])

    def stable(self, order, j, square, sign):
        """Test whether the group is a sorted prefix for sign(x-y) = sign.

        Dividing the cross difference by x-y gives a bilinear polynomial.
        Its sign on a rectangle is determined by the four corners.
        """
        a, b, c, e, d = square
        inside, outside = [], []
        cut = 2 * j - 1
        for i in order:
            if cut > 0:
                inside.append(i)
            cut -= self.counts[i]
            if cut < 0:
                outside.append(i)
        for x in (a, b):
            vx = self.values(x, d)
            for y in (c, e):
                if x != y:
                    vy = self.values(y, d)
                    if any(
                        sign * (x - y) * (vx[i] * vy[k] - vy[i] * vx[k]) > 0
                        for i in inside
                        for k in outside
                    ):
                        return False
                else:
                    der = tuple(sign * 2 * r * (r * x - t * d) for r, t, h, _ in self.sites)
                    if any(der[i] * vx[k] > vx[i] * der[k] for i in inside for k in outside):
                        return False
        return True

    def upper(self, square, threshold, explain=False):
        """Bound the best raw price, with max(threshold,H) as a free floor.

        A return of zero stands for a bound by H, not a zero product.
        """

        def answer(price, method):
            return (price, method) if explain else price

        a, b, c, e, d = square
        left, right = self.values(a, d), self.values(b, d)
        low, high = self.values(c, d), self.values(e, d)
        x = tuple(map(max, left, right))
        y = tuple(map(max, low, high))
        den = d ** (2 * self.n)
        crude = {j: value for value, j, _ in self.candidates(x, y)}
        peak = max(crude.values())
        if peak <= threshold * den:
            return answer(F(peak, den), "site")
        if self.centered(square):
            return answer(F(0), "slope")
        if a == c:
            orders = [(-1, ascending(left, right)), (1, ascending(right, left))]
        else:
            order = ascending(self.values(a + b, 2 * d), self.values(c + e, 2 * d))
            orders = [(1 if a >= e else -1, order)]
        # Breakpoints of the crude order need not be breakpoints of the
        # center order. Additional ranks are required for joint refinement.
        if len(crude) < self.m:
            # Each omitted value is bounded by an adjacent retained one,
            # but that gives no right to reuse its sharper stable-row cap.
            return answer(F(peak, den), "site")
        best = 0
        for sign, order in orders:
            for j, row in rows(order, self.counts, self.m):
                hi = crude[j]
                if hi > best and hi > threshold * den and self.stable(order, j, square, sign):
                    bound = peaktop(left, right, row) * peaktop(low, high, self.other(row))
                    hi = min(hi, bound)
                best = max(best, hi)
        return answer(F(best, den), "order" if best < peak else "site")
