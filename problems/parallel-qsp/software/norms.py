"""Continuous-domain squared norms. All final comparisons are integers."""
from dataclasses import dataclass
from functools import lru_cache
from heapq import heappush, heappop
from math import comb, lcm, prod

from algebra import mul, objects


def as_bernstein(p):
    """Integer numerators and a common denominator for Bernstein on [-1,1]."""
    n = len(p)-1
    if n == 0:
        return p[:], 1
    # p(2t-1)
    v = [0]*(n+1)
    for j, c in enumerate(p):
        for i in range(j+1):
            v[i] += c*comb(j, i)*(-1)**(j-i)
    d = lcm(*(comb(n, j) for j in range(n+1)))
    a = [(x << i)*(d//comb(n, i)) for i, x in enumerate(v)]
    return [sum(comb(j, i)*a[i] for i in range(j+1)) for j in range(n+1)], d


def halves(b):
    """de Casteljau at 1/2. Each child's denominator grows by 2^degree."""
    n = len(b)-1
    l, r = [], []
    while b:
        l.append(b[0] << (len(b)-1))
        r.append(b[-1] << (len(b)-1))
        b = [a+c for a, c in zip(b, b[1:])]
    return l, r[::-1], n


def ceil_div(a, b):
    return -(-a//b)


@dataclass(frozen=True)
class Enclosure:
    lo: int
    hi: int
    point: int

    def report(self):
        return [self.lo, self.hi, self.point]


class Domain:
    """S fixes the unit for each *squared* monic norm. B fixes the input mesh."""

    def __init__(self, roots, accuracy=36):
        self.z = objects(roots)
        self.n = len(self.z)
        self.B = B = 1 << roots["bits"]
        self.accuracy = accuracy
        self.S = 1 << (accuracy+4*self.n+20)
        self.upper = []
        for x, y in self.z:
            err = 8*(B+abs(x)+y)+16
            self.upper.append([x*x+y*y+err, -2*B*x, B*B])
        self.values = lru_cache(maxsize=16384)(self._values)
        self.norm = lru_cache(maxsize=65536)(self._norm)

    def _values(self, t):
        if abs(t) > self.B:
            raise ArithmeticError("sample outside the interval")
        return tuple((max(0, abs(t-x)-4)**2+max(0, y-4)**2)*self.S//(self.B**2)
                     for x, y in self.z)

    def _norm(self, group):
        """The claimed point realizes the lower bound. Subdivision proves the upper."""
        m, S, B = len(group), self.S, self.B
        if not m:
            return Enclosure(S, S, 0)
        p = [1]
        for i in group:
            p = mul(p, self.upper[i])
        b, den = as_bernstein(p)
        d = den*B**(2*m)
        best, point = -1, 0
        queue = []
        gap = 1 << (self.accuracy+3)

        def put(lo, hi, row, divisor):
            nonlocal best, point
            for t, v in ((lo, row[0]), (hi, row[-1])):
                if v*S > best*divisor:
                    score = v*S//divisor
                    if score > best:
                        best, point = score, t
            upper = ceil_div(max(row)*S, divisor)
            heappush(queue, (-upper, lo, hi, row, divisor))

        put(-B, B, b, d)
        while (-queue[0][0]-best)*gap > best:
            _, lo, hi, row, divisor = heappop(queue)
            if hi-lo < 2:
                raise ArithmeticError("insufficient dyadic resolution; increase --bits")
            mid = (lo+hi)//2
            left, right, n = halves(row)
            put(lo, mid, left, divisor << n)
            put(mid, hi, right, divisor << n)
        high = -queue[0][0]
        # Keep explicit slack for validation by a different interval method.
        high += max(1, high // gap)
        v = self.values(point)
        low = prod(v[i] for i in group)//(S**(m-1))
        if not low or (high-low)*(1 << self.accuracy) > low:
            raise ArithmeticError("root boxes too wide for norm tolerance; increase --bits")
        return Enclosure(low, high, point)

    def witness(self, part):
        bins = [sorted(a) for a in part]
        intervals = [self.norm(tuple(a)) for a in bins]
        return dict(bins=bins, norms=[v.report() for v in intervals])

    def score(self, part):
        return prod(self.norm(tuple(sorted(a))).hi for a in part)
