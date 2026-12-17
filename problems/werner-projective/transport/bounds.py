"""Fixed-point enclosures of the two filters, two grids and longitude factors."""

from math import isqrt

S = 10**100
D = 10**15
FINE = 8192
RINGS = 416
N = 2 * RINGS
ODD = range(1, 22, 2)


class Box:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert self.lo <= self.hi

    @staticmethod
    def rat(n, d=1):
        assert d > 0
        return Box(S * n // d, -(-S * n // d))

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, y):
        return Box(self.lo + y.lo, self.hi + y.hi)

    def __sub__(self, y):
        return Box(self.lo - y.hi, self.hi - y.lo)

    def __mul__(self, y):
        a, b, c, d = self.lo, self.hi, y.lo, y.hi
        if a >= 0:
            low = a * c if c >= 0 else b * c
            high = b * d if d >= 0 else a * d
        elif b <= 0:
            low = a * d if d >= 0 else b * d
            high = b * c if c >= 0 else a * c
        else:
            low, high = min(a * d, b * c), max(a * c, b * d)
        return Box(low // S, -(-high // S))

    def scale(self, a, b=1):
        assert b > 0
        if a < 0:
            return (-self).scale(-a, b)
        return Box(self.lo * a // b, -(-self.hi * a // b))

    def inv(self):
        assert self.lo > 0
        return Box(S * S // self.hi, -(-S * S // self.lo))

    def sqrt(self):
        assert self.lo >= 0
        return Box(isqrt(S * self.lo), 1 + isqrt(S * self.hi))

    def power(self, n):
        x, y = self, ONE
        while n:
            if n & 1:
                y = y * x
            n >>= 1
            if n:
                x = x * x
        return y

    def above(self, d):
        return -(-self.hi * d // S)

    def below(self, d):
        return self.lo * d // S

    def mag(self):
        return max(-self.lo, self.hi)


ZERO, ONE = Box(0), Box(S)


def pi():
    # Machin's formula. The next term bounds the alternating remainder.
    def atan(q):
        v = ZERO
        for j in range(90):
            v = v + Box.rat((-1) ** j, (2 * j + 1) * q ** (2 * j + 1))
        return v + Box(0, Box.rat(1, 181 * q**181).hi)

    return atan(5).scale(16) - atan(239).scale(4)


PI = pi()


def legendre(n, x):
    # x is in units of 1/S. At degree j the error in these units is
    # bounded by j(j+1)/2. See the recurrence argument in the paper.
    a, b = S, x
    yield a
    yield b
    for j in range(1, n):
        a, b = b, ((2 * j + 1) * x * b - j * a * S) // ((j + 1) * S)
        yield b


def bracket(n, hint, index):
    # The first root from the right has index 0.
    assert 0 < hint < 10**70
    lo, hi = hint * 10**30, (hint + 1) * 10**30
    a, b = list(legendre(n, lo)), list(legendre(n, hi))
    k = n * (n + 1) // 2
    sign = (-1) ** index
    assert sign * a[-1] < -k and sign * b[-1] > k
    if n != RINGS:
        # All P_0,...,P_n are positive at the right endpoint.
        assert index == 0 and min(b) > k
    return Box(lo, hi), [
        Box(x - k * (1 + hi - lo), x + k * (1 + hi - lo)) for x in a[:-1]
    ]


def gauss(hints):
    assert len(hints) == RINGS // 2
    out, prev = [], ONE
    for j, hint in enumerate(hints):
        z, p = bracket(RINGS, hint, j)
        assert z.hi < prev.lo
        prev = z
        r2 = ONE - z * z
        w = (r2 * (p[-1] * p[-1]).inv()).scale(2, RINGS**2)
        out.append((z, r2.sqrt(), w))
    total = sum((w for z, r, w in out), ZERO)
    assert total.lo <= S <= total.hi
    return out


def filter_moments(n, hint):
    # Coordinates in the basis (2j+1)P_j. Multiplication by t is tridiagonal.
    r, p = bracket(n, hint, 0)
    f = p + [ZERO] * 22

    def inner(q):
        return sum(
            ((a * b).scale(2 * j + 1) for j, (a, b) in enumerate(zip(p, q))), ZERO
        )

    normal = inner(f).inv()
    result = {}
    prev, curr = [ZERO] * len(f), f
    for k in range(21):
        nxt = []
        for j, v in enumerate(prev):
            left = curr[j - 1].scale(j)
            right = curr[j + 1].scale(j + 1) if j + 1 < len(f) else ZERO
            t = (left + right).scale(2 * k + 1, 2 * j + 1)
            nxt.append((t - v.scale(k)).scale(1, k + 1))
        prev, curr = curr, nxt
        if k % 2 == 0:
            result[k + 1] = normal * inner(curr)
    assert (result[1] - r).mag() < S // 10**35
    assert all(S * 99 < v.lo * 100 <= v.hi * 100 < 100 * S for v in result.values())
    return result


def cosines(n):
    # Entries are cos(j*pi/(2n)), first quadrant only.
    v = [ONE, ZERO]
    while len(v) < n + 1:
        w = [ZERO] * (2 * len(v) - 1)
        w[::2] = v
        for j in range(1, len(w) - 1, 2):
            k = min(j, len(w) - 1 - j)
            a = v[k] if j < len(v) else -v[k]
            w[j] = (ONE + a).scale(1, 2).sqrt()
        v = w
    assert len(v) == n + 1
    return v


def fejer():
    # Cosine transform for the first Fejer rule, folding the hemispheres.
    n = FINE
    tab = cosines(n)
    first = tab[::2]
    half = first + [-x for x in first[-2::-1]]
    full = half + half[-2:0:-1]
    assert len(full) == 2 * n
    # Drop to a smaller scale only inside this sum.
    scale = 10**38
    low = [x.below(scale) for x in full]
    high = [x.above(scale) for x in full]
    assert max(b - a for a, b in zip(low, high)) <= 2
    den = [4 * k * k - 1 for k in range(1, n // 2)]
    mask = 2 * n - 1
    assert (2 * n) & mask == 0 and S % scale == 0
    total = ZERO
    for i in range(1, n, 2):
        u = sum(low[(k * i) & mask] // d for k, d in enumerate(den, 1))
        # Each summand lies between the computed floor and that floor + 2.
        loss = Box(u, u + 2 * len(den)).scale(2 * S // scale)
        w = (ONE - loss).scale(2, n)
        assert w.lo > 0
        total = total + w
        yield tab[i], tab[n - i], w
    assert total.lo <= S <= total.hi


def longitude(m):
    # Fourier coefficient and sum of squares of all its nonzero aliases.
    if m == 0:
        return ONE, ZERO
    x = PI.scale(m, N)
    assert x.hi < S // 10

    def series(y, start):
        t, value = ONE, ONE
        for k in range(1, 28):
            t = -(t * y * y).scale(1, (2 * k + start) * (2 * k + start - 1))
            value = value + t
        return value + Box(0, (t * y * y).mag())

    sinc3 = series(x, 1).power(3)
    a = (
        Box.rat(11, 20)
        + series(x.scale(2), 0).scale(13, 30)
        + series(x.scale(4), 0).scale(1, 60)
        - sinc3 * sinc3
    )
    assert a.lo > 0
    return sinc3, a


def chi(l):
    return ONE - (PI * PI).scale(l * (l + 1), 2 * N * N)
