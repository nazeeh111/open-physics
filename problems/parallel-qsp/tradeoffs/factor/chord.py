"""Continuous log norms by exact dyadic subdivision, with no polynomial expansion.

At a test y let Q_i(y) be the squared distance to site i. For any T_i > 0,

  log |P(y)| <= log prod_i T_i^(m_i/2)
                    + sum_i m_i (Q_i(y) - T_i)/(2 T_i).

The right hand side is convex in y, so its maximum on a cell is at an end.
The tangent points T_i may be different for different factors in that cell.
See POLISH.md for the integer rounding bounds and the Markov stopping rule.
"""

from fractions import Fraction as Q
from math import lcm
from typing import NamedTuple

from check import insist
from peak import _half_log


class Bound(NamedTuple):
    lo: int
    hi: int
    at: int
    end: int | None
    cells: int


class Chord:
    """All x coordinates in this object use integers in units of 1 / grid."""

    def __init__(self, sites, degree, bits, limit=500000):
        self.bits = bits
        self.limit = limit
        self.grid = grid = 1 << (bits + 2 * degree.bit_length() + 8)
        coords = []
        size = 1
        for x, h in sites:
            d = lcm(x.denominator, h.denominator)
            a, v = int(x * d) * grid, int(h * d * d) * grid * grid
            coords.append((d, a, v))
            # An unclipped numerator is (d*y-a)^2+v. Clipping may add
            # at most (d*grid)^2, including on the initial cell.
            size = max(size, ((d * grid + abs(a)) ** 2 + v + (d * grid) ** 2).bit_length())
        self.degree = degree
        self.guard = (degree * (size + 8) + 8).bit_length() + 7
        self.precision = p = bits + self.guard
        self.half_two = _half_log(2, 1, p)
        self.coords = tuple(coords)
        self.den = tuple(_half_log((d * grid) ** 2, 1, p) for d, a, v in coords)

    def x(self, at):
        return Q(at, self.grid)

    def _product(self, terms):
        """Enclose 2^p times 1/2 log(prod q_i^m_i) for positive integers q_i."""
        p = self.precision
        mantissa = 1
        exponent = lower = extra = 0
        for val, count in terms:
            if count > 6:
                lower += count * _half_log(val, 1, p)
                extra += 2 * count
                continue
            mantissa *= val if count == 1 else val**count
            drop = mantissa.bit_length() - p
            if drop > 0:
                mantissa >>= drop
                exponent += drop
                # Rounding down loses < 1/mantissa in relative value.
                # This costs at most one tick of half-log at precision p.
                extra += 1
        lower += _half_log(mantissa, 1, p) + exponent * self.half_two
        return lower, lower + extra + 2 * (1 + exponent)

    def row(self, counts, witness=None, hint=None):
        """Find a dyadic lower witness or certify a supplied one.

        Search and verification use the same local rational inequalities.
        Verification has a fixed target, independent of all proposal scores.
        """
        insist(
            len(counts) == len(self.coords) and all(type(n) is int and n >= 0 for n in counts),
            "invalid counts",
        )
        n = sum(counts)
        insist(n <= self.degree, "row exceeds degree")
        g = self.grid
        fixed = witness is not None
        if fixed:
            insist(type(witness) is int and -g <= witness <= g, "invalid norm witness")
        if n == 0:
            insist(not fixed or witness == 0, "empty row has witness zero")
            return Bound(0, 0, 0, None, 0)
        p = self.precision
        pieces = tuple(
            (d, a, v, m, m << (p - 1))
            for (d, a, v), m in zip(self.coords, counts, strict=True)
            if m
        )
        denominator = sum(c * w for c, w in zip(counts, self.den, strict=True))
        allowance = 1 << (self.guard - 2)
        best = where = None
        # A cell settled by the chord at a global endpoint contributes
        # no obstruction to that endpoint being an exact maximizer.
        possible = {-g, g}
        end_scores = {}
        visited = 0

        def consider(y, low):
            nonlocal best, where
            if fixed and best is not None:
                insist(low <= best + allowance, "norm witness below a higher sample")
            if best is None or (not fixed and low > best):
                best, where = low, y

        def sample(y):
            terms = []
            for d, a, v, m, _ in pieces:
                q = (d * y - a) ** 2 + v
                if not q:
                    return None
                terms.append((q, m))
            lower, _ = self._product(terms)
            consider(y, lower)
            return lower

        if fixed:
            insist(sample(witness) is not None, "norm witness is a zero")
        for y in (-g, g):
            end_scores[y] = sample(y)
            if end_scores[y] is None:
                possible.discard(y)
        if not fixed and hint is not None and -g < hint < g:
            sample(hint)
        # Only try exact endpoint certification for current contenders.
        # Settling an inferior endpoint first can unnecessarily discard
        # the better endpoint as an exact common-maximum witness.
        possible = {y for y in possible if end_scores[y] == best}

        def anchored(y, other):
            # Tangency at y certifies the exact endpoint whenever the
            # sum of the slopes to the opposite end of this cell is <= 0.
            upper = 0
            for d, a, v, m, scaled in pieces:
                q = (d * y - a) ** 2 + v
                upper -= ((q - (d * other - a) ** 2 - v) * scaled) // q
            return upper <= 0

        # In the very last cells the squared polynomial has degree 2n.
        # Markov controls the unsampled distance if such a cell contains
        # the global maximum. This is a *global* stopping rule.
        todo = [(-g, g)]
        while todo:
            left, right = todo.pop()
            visited += 1
            insist(visited <= self.limit, "polish norm subdivision limit")
            if left in possible and anchored(left, right):
                possible.intersection_update((left,))
                continue
            if right in possible and anchored(right, left):
                possible.intersection_update((right,))
                continue
            if right - left == 1:
                sample(left)
                sample(right)
                possible.clear()
                continue
            mid = (left + right) // 2
            width = right - mid
            terms = []
            lower_left = lower_right = 0
            clipped = False
            for d, a, v, m, scaled in pieces:
                t, step = d * mid - a, d * width
                base, bend = t * t + v, step * step
                if base < bend:
                    base += bend
                    bend = 0
                    clipped = True
                slope = 2 * t * step
                lower_left += ((bend - slope) * scaled) // base
                lower_right += ((bend + slope) * scaled) // base
                terms.append((base, m))
            low, high = self._product(terms)
            if not clipped:
                consider(mid, low)
            upper = high + max(lower_left, lower_right) + len(pieces)
            if best is not None and upper <= best + allowance:
                for y in tuple(possible):
                    if upper > end_scores[y]:
                        possible.discard(y)
                continue
            # Last-in-first-out. Visit the more promising half first.
            halves = ((left, mid), (mid, right))
            todo.extend(halves if lower_left <= lower_right else halves[::-1])
        insist(best is not None, "no nonzero sample for the row")
        lo = (best - denominator - 2 * n) >> self.guard
        # The certified lower witness attains at least lo. The chord,
        # last-cell and denominator errors combined are below one tick.
        end = next((y // g for y in (-g, g) if y in possible), None)
        return Bound(lo, lo + 2, where, end, visited)
