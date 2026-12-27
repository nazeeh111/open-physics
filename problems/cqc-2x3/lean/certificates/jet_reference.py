"""Bivariate specialization of the 43-bit integer enclosure rules.

The routines run outside the proof kernel. They serve as a check of the
certificate data and as a source of proposed subdivisions and pivot lists.
"""
from functools import lru_cache


UNIT = 1 << 43


def need(value, message):
    if not value:
        raise ValueError(message)


def up(n, d=UNIT):
    return -((-n)//d)


def near(n):
    return (n+UNIT//2)//UNIT


def ratio(a, b):
    need(b > 0, "nonpositive denominator")
    return a*UNIT//b, up(a*UNIT, b)


def minus(p, q):
    return p[0]-q[1], p[1]-q[0]


def times(p, q):
    a, b = p
    c, d = q
    parts = a*c, a*d, b*c, b*d
    return min(parts)//UNIT, up(max(parts))


def divide(p, q):
    a, b = p
    c, d = q
    need(c > 0, "nonpositive interval divisor")
    return a*UNIT//(d if a >= 0 else c), up(b*UNIT, d if b <= 0 else c)


class Jet:
    __slots__ = ("data", "linear", "square", "size", "mag")

    def __init__(self, a, x, y, xx, xy, yy, lo, hi):
        self.data = a, x, y, xx, xy, yy, lo, hi
        self.linear = abs(x)+abs(y)
        self.square = abs(xx)+abs(xy)+abs(yy)
        self.size = abs(a)+self.linear+self.square
        self.mag = max(hi, -lo)
        need(lo <= hi, "empty remainder")

    def __add__(self, other):
        if other is ZERO:
            return self
        if self is ZERO:
            return other
        a, x, y, xx, xy, yy, lo, hi = self.data
        b, u, v, uu, uv, vv, s, t = other.data
        return Jet(a+b, x+u, y+v, xx+uu, xy+uv, yy+vv, lo+s, hi+t)

    def __neg__(self):
        if self is ZERO:
            return ZERO
        a, x, y, xx, xy, yy, lo, hi = self.data
        return Jet(-a, -x, -y, -xx, -xy, -yy, -hi, -lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if self.data == ZERO.data or other.data == ZERO.data:
            return ZERO
        if self.data == ONE.data:
            return other
        if other.data == ONE.data:
            return self
        return raw(self, other)

    def enclosure(self):
        a, x, y, xx, xy, yy, lo, hi = self.data
        w = abs(x)+abs(y)+abs(xy)
        return (a+lo-w+min(0, xx)+min(0, yy),
                a+hi+w+max(0, xx)+max(0, yy))

    def control(self, i, j):
        a, x, y, xx, xy, yy, lo, hi = self.data
        q = a+i*x+j*y+(xx if i else -xx)+i*j*xy+(yy if j else -yy)
        return q+lo, q+hi

    def attach(self, lo, hi):
        a, b = self.data[-2:]
        return Jet(*self.data[:6], a+lo, b+hi)

    def div_point(self, k):
        need(k > 0, "nonpositive center")
        if k > UNIT//1000:
            return raw(self, fraction(UNIT, k))
        parts = [ratio(n, k) for n in self.data[:6]]
        mid = [(a+b)//2 for a, b in parts]
        width = sum(b-z for (_, b), z in zip(parts, mid))
        lo, hi = divide(self.data[-2:], (k, k))
        return Jet(*mid, lo-width, hi+width)

    def inverse(self):
        k = self.data[0]
        if k < 0:
            return -(-self).inverse()
        v = (self-point(k)).div_point(k)
        lo, hi = v.enclosure()
        need(lo > -UNIT, "unsafe reciprocal")
        h = lo, hi
        a, b = divide(times(times(h, h), h), (UNIT+lo, UNIT+hi))
        return (ONE-v+raw(v, v)).attach(-b, -a).div_point(k)


def point(k):
    return Jet(k, 0, 0, 0, 0, 0, 0, 0)


ZERO = point(0)
ONE = point(UNIT)
TWO = point(2*UNIT)


def raw(p, q):
    """Full product including the bound for ten coefficient roundings."""
    a, x, y, xx, xy, yy, _, _ = p.data
    b, u, v, uu, uv, vv, _, _ = q.data
    loss = p.linear*q.square+p.square*(q.linear+q.square)
    error = loss+p.size*q.mag+(q.size+q.mag)*p.mag
    rem = up(error)+5
    return Jet(near(a*b), near(a*u+b*x), near(a*v+b*y), near(a*uu+b*xx+x*u),
               near(a*uv+b*xy+y*u+x*v), near(a*vv+b*yy+y*v), -rem, rem)


def interval(p):
    lo, hi = p
    m = (lo+hi)//2
    return Jet(m, 0, 0, 0, 0, 0, lo-m, hi-m)


@lru_cache(32768)
def fraction(a, b):
    return interval(ratio(a, b))


def coordinate(p, first):
    a, b = p
    m = (a+b)//2
    return Jet(m, b-m if first else 0, 0 if first else b-m, 0, 0, 0, 0, 0)


def patch(X, Y, XY, values):
    a, b, d, e = (ratio(i, 10**11) for i in values)
    u = minus(d, a)
    return (interval(a)+raw(X, interval(u))+raw(Y, interval(minus(b, a)))+
            raw(XY, interval(minus(minus(e, b), u))))


def linear(left, right, X):
    return fraction(left, 10**8)+raw(X, fraction(right-left, 10**8))


def attach_tail(p, t, n):
    r = t.enclosure()[1]
    need(0 <= r < UNIT and 0 <= n <= 40000, "radius or truncation length")
    h = UNIT
    for _ in range(n):
        h = up(h*r)
    return p.attach(0, up(h*UNIT, UNIT-r))


def curves(z, n):
    t = raw(z, z)
    d = e = ZERO
    for i in reversed(range(n)):
        d = raw(d, t)+fraction(1, 2*i+3)
        e = raw(e, t)+interval(minus(ratio(1, 2*i+5), ratio(1, 3*(2*i+3))))
    return attach_tail(d, t, n), -attach_tail(raw(z, e), t, n)


def mixed(x, z, n):
    s, t = raw(x, x), raw(z, z)
    power = base = ONE
    total = ZERO
    for i in range(n):
        delta = base-raw(power, fraction(79*(i+1), 100))
        total += raw(delta, fraction(1, 2*i+3))
        power = raw(power, t)
        base = raw(s+t, base)+power
    return attach_tail(total, s+t, n)


def rescale(center, width, bounds, x):
    grid = 10**8
    pivot, residue = divmod(center*grid, grid+width)
    lo, hi = bounds
    need(lo >= pivot or hi <= pivot, "cell crosses an active pivot")
    shrink = grid-50 if residue else grid
    sign = 1 if lo >= pivot else -1
    numerator = fraction((grid+width)*shrink*(grid+sign*pivot), grid**3)
    return raw(numerator, (ONE+x if sign == 1 else ONE-x).inverse())


def pivots(M, order):
    """Elimination with the first quotient choice at every pair of indices."""
    n = len(M)
    need(len(order) == n and set(order) == set(range(n)), "pivot order")
    A = [row[:] for row in M]
    limits = []
    for pos, key in enumerate(order):
        pivot = A[key][key]
        limits.append(pivot[0])
        if pivot[0] <= 0:
            return limits
        rest = order[pos+1:]
        for i in rest:
            v = divide(A[i][key], pivot)
            for j in rest:
                A[i][j] = minus(A[i][j], times(v, A[j][key]))
    return limits


def check_controls(table, schedules):
    n = len(table)
    need(len(schedules) == 9, "nine controls required")
    least = None
    for t, word in enumerate(schedules):
        u, v = divmod(t, 3)
        mat = [[table[max(i, j)][min(i, j)].control(u-1, v-1)
                for j in range(n)] for i in range(n)]
        limits = pivots(mat, [int(i) for i in word])
        if min(limits) <= 0:
            return False, (t, len(limits)-1, min(limits))
        least = min(limits) if least is None else min(least, *limits)
    return True, least
