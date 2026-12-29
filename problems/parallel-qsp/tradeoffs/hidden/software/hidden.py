"""Allocate k degree-q rows with public counts and hidden polynomial sites.

Use allocate(k, q, counts, compare, beta, bounds) with a callback compare
returning the exact sign of F(a)+F(b)-F(c)-F(d) for normalized log norms.
No value or coordinate oracle is used. beta is the public tolerance in
units of h*D, passed as an integer or Fraction. For a table selected with
no comparisons, use blind(k, q, counts, criterion).
"""

from fractions import Fraction
from math import ceil
from typing import NamedTuple

# ceil(exp(64)), certified by a Taylor enclosure in tests.py.
THRESHOLD = 6235149080811616882909238709


class Run(NamedTuple):
    table: tuple
    calls: int
    stop: str


def _need(test, explanation):
    if not test:
        raise ValueError(explanation)


def _data(k, q, counts, bounds):
    _need(type(k) is int and k >= 2 and type(q) is int and q >= 1, "bad k or q")
    totals = tuple(counts)
    _need(
        len(totals) == 3 and all(type(i) is int and i >= 0 for i in totals),
        "three counts required",
    )
    _need(sum(totals) == k * q, "wrong total degree")
    box = ((0, q),) * 3 if bounds is None else tuple(tuple(pair) for pair in bounds)
    _need(len(box) == 3, "three count intervals required")
    for pair, n in zip(box, totals, strict=True):
        _need(len(pair) == 2 and all(type(i) is int for i in pair), "integer bounds required")
        lo, hi = pair
        _need(
            0 <= lo <= hi <= q and k * lo <= n <= k * hi, "invalid or infeasible count interval"
        )
    return totals, box


def _inside(u, box):
    return all(lo <= n <= hi for n, (lo, hi) in zip(u, box, strict=True))


def _table(k, totals, box, pairs):
    result = {}
    for row, times in pairs:
        _need(
            times >= 0 and _inside(row, box) and k * sum(row) == sum(totals), "infeasible table"
        )
        if times:
            result[row] = result.get(row, 0) + times
    _need(sum(result.values()) == k, "wrong number of rows")
    for j, m in enumerate(totals):
        _need(sum(times * r[j] for r, times in result.items()) == m, "wrong column sum")
    return tuple(sorted(result.items()))


def _shift(row, v, j=1):
    return tuple(a + j * b for a, b in zip(row, v, strict=True))


def _sub(u, v):
    return _shift(u, v, -1)


def _det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def _size(v):
    return v[0] ** 2 + v[1] ** 2


def _weights(tri, point, total):
    y, x, z = tri
    c, s = _sub(x, y), _sub(z, y)
    delta = _det(c, s)
    _need(abs(delta) == 1, "not unimodular")
    t = _shift(point, y, -total)
    d, b = _det(t, s) * delta, _det(c, t) * delta
    return (total - d - b, d, b)


def _face(k, q, totals, box):
    # Equality in any bound forces equality in every row.
    for i, (lo, hi) in enumerate(box):
        if totals[i] not in (lo * k, hi * k):
            continue
        j, l = (i + 1) % 3, (i + 2) % 3
        low, tail = divmod(totals[j], k)

        def row(n, i=i, j=j, l=l):
            u = [0] * 3
            u[i], u[j] = totals[i] // k, n
            u[l] = q - u[i] - n
            return tuple(u)

        result = [(row(low), k - tail)]
        if tail:
            result.append((row(low + 1), tail))
        return _table(k, totals, box, result)
    return None


def _reach(u, v, box):
    return min(
        ((hi if b > 0 else lo) - a) // b for a, b, (lo, hi) in zip(u, v, box, strict=True) if b
    )


def _last(yes, no, predicate):
    """Greatest true index of a nonincreasing predicate, given a true/false bracket."""
    while no - yes > 1:
        j = (yes + no) // 2
        if predicate(j):
            yes = j
        else:
            no = j
    return yes


class _Strip:
    """Map a piece number to the four lattice rows of an exchange."""

    def __init__(self, trial, tri):
        y, x, z = tri
        c, s = _sub(x, y), _sub(z, y)
        if _size(s) > _size(c):
            c, s = s, c
            x, z = z, x
        _, d, b = _weights((y, x, z), trial.target, trial.den)
        self.den, self.d, self.b, self.w = trial.den, d, b, trial.den - d
        self.y, self.x, self.s, self.less = y, x, s, trial.less
        left = _reach(y, tuple(-a for a in s), trial.box)
        right = _reach(x, s, trial.box)
        self.end = min((trial.den * right - b - 1) // self.w, (b + trial.den * left) // d)
        _need(0 <= self.end < 2 * trial.q, "bad strip bounds")

    def piece(self, index):
        _need(0 <= index <= self.end, "invalid strip piece")
        i, z = divmod(self.b + self.w * index, self.den)
        j = i - index
        _need(z > 0 and z != self.d, "ambiguous event")
        return (
            _shift(self.y, self.s, j),
            _shift(self.y, self.s, j + 1),
            _shift(self.x, self.s, i),
            _shift(self.x, self.s, i + 1),
            z,
        )

    def negative(self, index):
        if index > self.end:
            return False
        u, up, v, vp, _ = self.piece(index)
        return self.less(u, vp, v, up)

    def endpoint(self, index):
        u, up, v, vp, z = self.piece(index)
        return (vp, u, up) if z > self.d else (u, v, vp)

    def optimum(self):
        # Piece zero is known negative.
        n = 1
        while self.negative(n):
            n *= 2
        return self.endpoint(_last(n // 2, n, self.negative))

    def partial(self, N, g, q):
        # Called only when piece N was strictly negative.
        if g:
            # g >= 4. At the upper index the grid passes every strip.
            lower_exponent = g.bit_length() - 1
            upper = ((2 * q).bit_length() + lower_exponent - 1) // lower_exponent

            def grid(j):
                return N * g**j
        else:
            upper = N * (2 * q // N).bit_length()

            def grid(j):
                a, b = divmod(j, N)
                return (N + b) << a

        index = _last(0, upper, lambda j: self.negative(grid(j)))
        return self.endpoint(grid(index))


class _Problem:
    def __init__(self, k, q, totals, box, compare):
        self.k, self.q, self.m, self.box = k, q, totals, box
        self.calls, self.compare = 0, compare
        h = 10 * k * (q + 1)
        self.den = h * h
        self.target = _shift(tuple(a * (self.den // k) for a in totals), (h, 1, -1 - h))
        i, a = divmod(self.target[0], self.den)
        j, b = divmod(self.target[1], self.den)

        def row(x, y):
            return (x, y, q - x - y)

        corner = row(i, j) if a + b < self.den else row(i + 1, j + 1)
        self.initial = (corner, row(i + 1, j), row(i, j + 1))

    def check(self, tri):
        _need(all(_inside(u, self.box) for u in tri), "outside polygon")
        _need(min(_weights(tri, self.target, self.den)) > 0, "lost perturbed point")
        _need(min(_weights(tri, self.m, self.k)) >= 0, "lost true mean")

    def less(self, a, b, c, d):
        _need(_shift(a, b) == _shift(c, d), "not a parallelogram")
        _need(all(_inside(u, self.box) for u in (a, b, c, d)), "invalid query")
        _need(abs(_det(_sub(c, a), _sub(d, a))) == 1, "invalid parallelogram area")
        self.calls += 1
        sign = self.compare(a, b, c, d)
        _need(type(sign) is int and sign in (-1, 0, 1), "expected a ternary sign")
        return sign < 0

    def candidate(self, tri, i):
        y, x, z = tri[i:] + tri[:i]
        return (y, x, z) if _inside(_shift(x, _sub(z, y)), self.box) else None

    def first(self, tri, choices):
        for i in choices:
            cand = self.candidate(tri, i)
            if cand:
                y, x, z = cand
                if self.less(y, _shift(x, _sub(z, y)), x, z):
                    return cand
        return None

    def flip(self, cand):
        # Return the survivor first. The edge opposite it is the new diagonal.
        y, x, z = cand
        _, a, b = _weights(cand, self.target, self.den)
        _need(a != b, "simultaneous events")
        tri = (x if a > b else z, y, _shift(x, _sub(z, y)))
        self.check(tri)
        return tri

    def prefix(self):
        # A: test the apex that changes the anchor twice.
        tri = self.initial
        c = max(range(3), key=lambda j: self.m[j])
        anchor = next(
            i for i, y in enumerate(tri) if abs(sum(u[c] for u in tri) - 3 * y[c]) == 2
        )
        edge = self.first(tri, (anchor,))
        if edge:
            tri = self.flip(edge)
            edge = self.first(tri, (1, 2))
        else:
            edge = self.first(tri, (i for i in range(3) if i != anchor))
        if not edge:
            return tri, "support"
        tri = self.flip(edge)

        # B: only the third planned flip in either possible strip needs a sign.
        for i in (1, 2):
            cand = self.candidate(tri, i)
            if cand:
                lines = _Strip(self, cand)
                if lines.negative(2):
                    return lines.endpoint(2), "three flips"
        return tri, "short strips"

    def finish(self, tri, reason):
        self.check(tri)
        table = _table(
            self.k, self.m, self.box, zip(tri, _weights(tri, self.m, self.k), strict=True)
        )
        return Run(table, self.calls, reason)

    def search(self, beta):
        self.check(self.initial)
        tri = self.initial
        N, g = None, None
        if beta >= Fraction(15, 16):
            if self.q >= THRESHOLD:
                tri, reason = self.prefix()
                self.check(tri)
                _need(self.calls <= 5, "prefix count")
                if beta >= 1 or reason == "support":
                    return self.finish(tri, reason)
                N = 1024
                g = min(2 * self.q + 1, 1 // (4 * (1 - beta)))
        elif beta:
            cutoff = ceil(Fraction(576 * self.k**2, self.k**2 // 4) / beta)
            if cutoff < self.q:
                N = cutoff
        for _ in range(2 * self.q.bit_length() + 5):
            cand = self.first(tri, range(3))
            if not cand:
                return self.finish(tri, "support")
            strip = _Strip(self, cand)
            if N is not None:
                if _size(strip.s) >= N * N:
                    return self.finish(tri, "width")
                if strip.negative(N):
                    return self.finish(
                        strip.partial(N, g, self.q), "geometric" if g else "dyadic"
                    )
            tri = strip.optimum()
            self.check(tri)
        raise ValueError("phase bound exceeded; check the oracle")


def allocate(k, q, counts, compare, beta=0, bounds=None):
    """Return Run(table, calls, stop) for an error at most beta*h*D.

    Each (row, repetitions) in table is in original column order.
    The function compare(a,b,c,d) returns int -1,0,1 according to the
    sign of F(a)+F(b)-F(c)-F(d). It must give exact, consistent answers.
    bounds, if provided, is a triple of integer intervals in [0,q].
    """
    m, box = _data(k, q, counts, bounds)
    _need(type(beta) in (int, Fraction) and beta >= 0, "nonnegative rational beta required")
    _need(callable(compare), "a comparison oracle is required")
    simple = _face(k, q, m, box)
    if simple is not None:
        return Run(simple, 0, "face")
    if all(n % k == 0 for n in m):
        return Run(((tuple(n // k for n in m), k),), 0, "equal rows")
    return _Problem(k, q, m, box, compare).search(Fraction(beta))


def _small(k, q, m, box):
    # Concatenate the inventory, then deal cyclically. Slice only at boundaries.
    cuts = [0, m[0], m[0] + m[1], k * q]
    marks = sorted({k, *(v % k for v in cuts)})
    pairs = []
    for i, j in zip(marks, marks[1:]):
        prev = [(v + k - 1 - i) // k for v in cuts]
        row = tuple(b - a for a, b in zip(prev, prev[1:]))
        pairs.append((row, j - i))
    return _table(k, m, box, pairs)


def _expected(k, q, a, b, minor):
    e = min(b, max(0, Fraction(b * (3 * a + b - k), k + 2 * b)))
    if k != 3 or b != 1:
        return Fraction(e)
    # A dyadic estimate of the logarithmic adjustment. The O(1/L)
    # perturbation in this probability contributes at most O(1) log loss.
    L = q.bit_length()
    m = ((k + minor) // k).bit_length() - 1
    U = L + 1 - m
    W = max(0, L.bit_length() - 1 - m)
    correction = min(Fraction(2, 15), Fraction(4 * W, 5 * U))
    return e - correction if a == 2 else e + correction


def blind(k, q, counts, criterion="worst"):
    """Distribution of (weight, table) pairs for three genuine sites, no bands.

    The options are "worst" for a deterministic table, "half" for a
    success probability at least one half and "expected" for mean
    log loss. The guarantees are asymptotic with universal O(k) error.
    """
    _need(criterion in ("worst", "half", "expected"), "unknown criterion")
    m, box = _data(k, q, counts, None)
    if q < 12:
        return ((Fraction(1), _small(k, q, m, box)),)
    fill, i, j = sorted(range(3), key=lambda r: -m[r])
    minor = m[j]
    a, b = m[i] % k, m[j] % k
    complement = a + b > k
    if complement:
        a, b = k - a, k - b
    if a < b:
        i, j = j, i
        a, b = b, a

    def table(e):
        _need(type(e) is int and 0 <= e <= b, "overlap out of bounds")
        pairs = []
        for x, y, n in ((1, 1, e), (1, 0, a - e), (0, 1, b - e), (0, 0, k - a - b + e)):
            if n == 0:
                continue
            if complement:
                x, y = 1 - x, 1 - y
            u = [0] * 3
            u[i], u[j] = m[i] // k + x, m[j] // k + y
            u[fill] = q - u[i] - u[j]
            pairs.append((tuple(u), n))
        return _table(k, m, box, pairs)

    if criterion == "worst":
        Z = (k // 2 + 1) // 2
        T = (3 * k // 2 + 1) ** 2 // 8
        denom = k - a + b
        e = max(0, b - Z, a - T // denom if denom else 0)
        _need(e <= min(b, Z) and (a + b) * (k - a - b + e) <= T, "bad integer overlap")
        return ((Fraction(1), table(e)),)
    if criterion == "half":
        if not b:
            return ((Fraction(1), table(0)),)
        return ((Fraction(1, 2), table(0)), (Fraction(1, 2), table(b)))
    e = _expected(k, q, a, b, minor)
    lo = e // 1
    if lo == e:
        return ((Fraction(1), table(lo)),)
    return ((1 + lo - e, table(lo)), (e - lo, table(lo + 1)))
