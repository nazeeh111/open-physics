"""Certified log norms and rational probes for products of complex linear factors.

Sites are (a,b), meaning a + i*b, with b nonnegative and rational.
With squared=True the second entry instead specifies the squared imaginary part.
No expansion in the total degree, floating-point arithmetic or dependencies.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import pairwise
from math import comb, factorial, lcm


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _natural(n):
    _require(type(n) is int and n >= 0, "nonnegative integer required")
    return n


def _rational(x):
    _require(type(x) in (int, Fraction), "expected a rational or integer")
    return Fraction(x)


def _series(a, b, precision, stride):
    """Lower approximation to atanh(a/b) with error <= 4m+1 units."""
    if not a:
        return 0, 0
    z = (a << precision) // b
    z2 = (z * z) >> precision
    m = (precision + stride - 1) // stride
    total = 0
    for j in range(1, 2 * m, 2):
        total += z // j
        z = (z * z2) >> precision
    return total, 4 * m + 1


@lru_cache(maxsize=4096)
def _table(k, precision):
    # Half the log of k/128 for 128 <= k <= 256, including log(2)/2.
    return _series(k - 128, k + 128, precision, 3)


def _half_log(a, b, precision):
    """Return c with c <= 2**precision log(a/b)/2 <= c+2."""
    _require(a > 0 and b > 0, "zero distance")
    if a == b:
        return 0
    e = a.bit_length() - b.bit_length()
    if e >= 0:
        b <<= e
    else:
        a <<= -e
    if a < b:
        a <<= 1
        e -= 1
    # The reduced ratio is in [1,2). Remove a cached k/128 first.
    t = a << 7
    k = t // b
    r = k * b
    guard = 10 + (precision + 1).bit_length() + (abs(e) + 1).bit_length()
    while True:
        p = precision + guard
        x, dx = _table(256, p)
        y, dy = _table(k, p)
        z, dz = _series(t - r, t + r, p, 16)
        if abs(e) * dx + dy + dz <= 1 << guard:
            return (e * (x + dx if e < 0 else x) + y + z) >> guard
        guard *= 2


def _mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return tuple(out)


def _basis(site):
    # Integer coefficients, descending order. The log slope is num / den.
    D, A, H = site
    if not H:
        return (D,), (D, -A)
    return (D * D, -A * D), (D * D, -2 * A * D, A * A + H)


def _eval(p, t):
    y = 0
    for c in p:
        y = y * t + c
    return y


@lru_cache(maxsize=64)
def _conversion(n):
    return tuple(
        tuple(comb(j, i) * (factorial(n) // comb(n, i)) for i in range(j + 1))
        for j in range(n + 1)
    )


def _controls(p, left, right):
    """Bernstein controls up to a common positive factor on [left,right]."""
    w = right - left
    a = [p[0]]
    for c in p[1:]:
        a = [a[0] * left + c] + [x * w + y * left for x, y in pairwise(a)] + [a[-1] * w]
    return [sum(x * y for x, y in zip(a, row)) for row in _conversion(len(p) - 1)]


def _split(c):
    left, right = [], []
    while c:
        left.append(c[0] << (len(c) - 1))
        right.append(c[-1] << (len(c) - 1))
        c = [x + y for x, y in pairwise(c)]
    return left, right[::-1]


def _root(p, left, right):
    """Find the sole interior + to - crossing. Newton proposals are checked."""
    x = (left + right) // 2
    # A bounded number of exact integer Newton steps speeds up simple roots.
    for _ in range(2 * (right - left).bit_length().bit_length() + 6):
        if right - left <= 1:
            break
        dy, y = 0, p[0]
        for c in p[1:]:
            dy, y = dy * x + y, y * x + c
        if not y:
            return 2 * x
        if y > 0:
            left = x
        else:
            right = x
        t = x - y // dy if dy else (left + right) // 2
        if t == x and dy:
            t = x + (1 if y > 0 else -1)
        x = t if left < t < right else (left + right) // 2
    while right - left > 1:
        x = (left + right) // 2
        y = _eval(p, x)
        if not y:
            return 2 * x
        if y > 0:
            left = x
        else:
            right = x
    return left + right


def _mixed_gap(p, left, right, cutoff):
    """Return doubled grid coordinates covering all maxima in one real gap."""
    controls = _controls(p, left, right)
    start = next(t for t in controls if t)
    end = next(t for t in reversed(controls) if t)
    if start < 0:
        yield 2 * left
    if end > 0:
        yield 2 * right
    todo = [(left, right, controls)]
    while todo:
        a, b, c = todo.pop()
        if min(c) >= 0 or max(c) <= 0:
            continue
        signs = [t > 0 for t in c if t]
        if sum(x != y for x, y in pairwise(signs)) == 1:
            if signs[0]:
                yield _root(p, a, b)
            continue
        if b - a <= cutoff:
            yield a + b
            continue
        m = (a + b) // 2
        _require(2 * m == a + b, "nonintegral subdivision")
        lhs, rhs = _split(c)
        if (
            not lhs[-1]
            and next(t for t in reversed(lhs) if t) > 0
            and next(t for t in rhs if t) < 0
        ):
            yield 2 * m
        todo.append((a, m, lhs))
        todo.append((m, b, rhs))


class Peak:
    """Certified interval oracle for unsquared norms on [-1,1]."""

    def __init__(self, sites, bits=90, *, squared=False):
        self._bits = _natural(bits)
        self._sites = tuple((_rational(a), _rational(b)) for a, b in sites)
        _require(len(set(self._sites)) == len(self._sites), "merge duplicate sites")
        _require(all(b >= 0 for a, b in self._sites), "negative imaginary part")
        coords = []
        for a, b in self._sites:
            D = lcm(a.denominator, b.denominator)
            height = b if squared else b * b
            coords.append((D, int(D * a), int(D * D * height)))
        self._coords = tuple(coords)
        self._banned = frozenset(a for a, b in self._sites if not b and -1 <= a <= 1)
        self._den = lcm(*(a.denominator for a in self._banned))
        self._bases = tuple(map(_basis, self._coords))
        self._terms = lru_cache(maxsize=256)(self._make_terms)
        self._values = lru_cache(maxsize=16384)(self._at)
        self._points = lru_cache(maxsize=8192)(self._candidates)
        self._norm = lru_cache(maxsize=8192)(self._compute)
        self._ends = lru_cache(maxsize=8192)(self._certify_endpoint)

    @property
    def sites(self):
        return self._sites

    @property
    def bits(self):
        return self._bits

    def _counts(self, counts):
        counts = tuple(counts)
        _require(len(counts) == len(self.sites), "wrong number of counts")
        for c in counts:
            _natural(c)
        return counts

    def _make_terms(self, support):
        terms = []
        for i in support:
            p = self._bases[i][0]
            for j in support:
                if i != j:
                    p = _mul(p, self._bases[j][1])
            terms.append(p)
        # Precompute the gap endpoints at the common denominator before
        # choosing a dyadic resolution for this particular multiplicity row.
        D = self._den
        real = [self.sites[i][0] for i in support if not self.sites[i][1]]
        cuts = sorted({-D, D} | {int(a * D) for a in real if -1 < a < 1})
        signs = sum(a > -1 for a in real)
        gaps = [(x, y, (signs - j) % 2) for j, (x, y) in enumerate(pairwise(cuts))]
        rows = tuple(
            tuple(D**i * c for c in row) for i, row in enumerate(zip(*terms, strict=True))
        )
        return rows, gaps, len(real) == len(support)

    def _at(self, x, precision):
        p, q = x.numerator, x.denominator
        return tuple(
            _half_log((D * p - A * q) ** 2 + H * q * q, (D * q) ** 2, precision)
            for D, A, H in self._coords
        )

    def values(self, x, precision):
        """Return integer lower logs with two units of error. Use |x| <= 1 for norms."""
        return self._values(_rational(x), _natural(precision))

    def _shift(self, n):
        return (self.bits + 1) // 2 + 2 * n.bit_length() + 4

    def _candidates(self, counts):
        n = sum(counts)
        if not n:
            return (Fraction(0) if 0 not in self._banned else Fraction(1, 2 * self._den),)
        shift = self._shift(n)
        grid = self._den << shift
        support = tuple(i for i, c in enumerate(counts) if c)
        active = tuple(counts[i] for i in support)
        terms, gaps, all_real = self._terms(support)
        p = tuple(
            sum(x * m for x, m in zip(row, active, strict=True)) << (shift * i)
            for i, row in enumerate(terms)
        )
        rev = tuple(-v for v in p)
        probes = set()
        for a, b, negative in gaps:
            # Each gap length is divisible by 2**shift. Stop after shift
            # halvings, or earlier if a sign or unique crossing is known.
            left, right = a << shift, b << shift
            poly = rev if negative else p
            if all_real:
                if _eval(poly, left) <= 0:
                    probes.add(2 * left)
                elif _eval(poly, right) >= 0:
                    probes.add(2 * right)
                else:
                    probes.add(_root(poly, left, right))
            else:
                probes.update(_mixed_gap(poly, left, right, 2 * self._den))
        result = []
        for t in sorted(probes):
            x = Fraction(t, 2 * grid)
            if x in self._banned:
                x += Fraction(-1 if x == 1 else 1, grid * grid)
            _require(-1 <= x <= 1 and x not in self._banned, "unsafe probe")
            result.append(x)
        _require(bool(result), "missing maximum")
        return tuple(result)

    def probes(self, counts):
        """Return rational probes for the local maxima and unresolved cells."""
        return list(self._points(self._counts(counts)))

    def _compute(self, counts):
        n = sum(counts)
        pts = self._points(counts)
        if not n:
            return 0, 0, pts[0]
        extra = n.bit_length() + 2

        def score(x):
            v = self._values(x, self.bits + extra)
            return sum(c * a for c, a in zip(counts, v, strict=True))

        best, x = max((score(x), x) for x in pts)
        lo = best >> extra
        hi = -((-(best + 2 * n + (1 << (extra - 3)))) >> extra)
        _require(0 <= hi - lo <= 2, "norm enclosure width")
        return lo, hi, x

    def row(self, counts):
        """Return (lo,hi,x), in units of 2**-bits, and a rational lower witness."""
        return self._norm(self._counts(counts))

    def _certify_endpoint(self, counts):
        n = sum(counts)
        if not n:
            # The empty product attains its norm everywhere.
            return -1
        grid = self._den << self._shift(n)
        pts = self._points(counts)
        extra = n.bit_length() + 2
        precision = self.bits + extra
        allowance = 2 * n + (1 << (extra - 3))

        def score(x):
            values = self._values(x, precision)
            return sum(a * c for a, c in zip(counts, values, strict=True))

        for side in (-1, 1):
            end = Fraction(side)
            marker = end
            if end in self._banned:
                if any(a and z == (end, 0) for a, z in zip(counts, self.sites, strict=True)):
                    continue
                marker -= Fraction(side, grid * grid)
            # A probe for any interior maximum begins at least 1/(2*grid)
            # from either endpoint and moves by at most 1/grid**2. Thus
            # only a probe for this particular endpoint can equal marker.
            if marker not in pts:
                continue
            if marker == end:
                lower = score(end)
            else:
                # Evaluate the endpoint itself, omitting inactive factors.
                lower = sum(
                    a * _half_log((D * side - A) ** 2 + H, D * D, precision)
                    for a, (D, A, H) in zip(counts, self._coords, strict=True)
                    if a
                )
            if all(lower > score(y) + allowance for y in pts if y != marker):
                return side
        return None

    def endpoint(self, counts):
        """Return -1 or 1 only for a certified exact maximum, else None.

        The constant product returns -1. An inactive endpoint may be a
        maximum even though it is excluded from the list of safe probes.
        """
        return self._ends(self._counts(counts))
