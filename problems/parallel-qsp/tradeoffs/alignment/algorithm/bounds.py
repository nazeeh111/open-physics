"""Certified squared products by nonnegative dyadic arithmetic on [-1,1]."""
from math import lcm

from packet_io import require


def log_series(x, y, bits):
    """Bound 2^bits times 2 atanh(x/y) for 0 <= x/y <= 1/3."""
    require(0 <= 3*x <= y and y > 0, "logarithm range")
    m = bits//3+1
    t = (x << bits)//y
    a, b, result = x*x, y*y, 0
    for j in range(m):
        result += 2*t//(2*j+1)
        t = t*a//b
    # Every odd power lost at most 9/8 ticks. The final tail costs one.
    return result, result+4*m+1


def log_dyadic(value, bits):
    """Enclose 2^bits ln(a * 2^e). The returned integers are outward bounds."""
    a, e = value
    require(a > 0, "zero logarithm")
    p = a.bit_length()-1
    e += p
    guard = abs(e).bit_length()+20
    lo, hi = log_series(a-(1 << p), a+(1 << p), bits+guard)
    l2, h2 = log_series(1, 3, bits+guard)
    lo += min(e*l2, e*h2)
    hi += max(e*l2, e*h2)
    return lo >> guard, -((-hi) >> guard)


def larger(x, y):
    """Compare arbitrary exponents without expanding the common scale."""
    a, m = x
    b, n = y
    if not a or not b:
        return a > b
    c, d = a.bit_length(), b.bit_length()
    if c+m != d+n:
        return c+m > d+n
    return a << d > b << c


class Arithmetic:
    """Numbers are pairs (unsigned mantissa, signed power of two)."""

    def __init__(self, precision):
        self.precision = precision

    def trim(self, a, e, up):
        lost = a.bit_length()-self.precision
        if lost <= 0:
            return a, e
        return (-((-a) >> lost) if up else a >> lost), e+lost

    def multiply(self, x, y, up):
        return self.trim(x[0]*y[0], x[1]+y[1], up)

    def power(self, a, e, count, up):
        if count == 1:
            return self.trim(a, e, up)
        x = self.trim(a, e, up)
        y = (1, 0)
        while count:
            if count & 1:
                y = self.multiply(y, x, up)
            count >>= 1
            if count:
                x = self.multiply(x, x, up)
        return y

    def product(self, values, up):
        ans = (1, 0)
        for a, count in values:
            ans = self.multiply(ans, self.power(a, 0, count, up), up)
        return ans


class Norms:
    """Products of integer quadratic values. Common root scales cancel."""

    def __init__(self, k, n, sites, bits):
        self.test_bits = bits+k.bit_length()+5
        self.grid = g = 1 << (self.test_bits+2*n.bit_length()+10)
        self.math = Arithmetic(self.test_bits+2*n.bit_length()+30)
        self.sites = []
        for x, h, _ in sites:
            d = lcm(x.denominator, h.denominator)
            a, v = int(x*d)*g, int(h*d*d)*g*g
            self.sites.append((d, a, v))

    def endpoints(self, counts):
        g = self.grid
        values = [((g*d+abs(a))**2+v, c)
                  for (d, a, v), c in zip(self.sites, counts, strict=True)]
        return self.math.product(values, False), self.math.product(values, True)

    def row(self, counts, supplied=None, limit=50000):
        g, calc = self.grid, self.math
        parts = [(d, a, h, c)
                 for (d, a, h), c in zip(self.sites, counts, strict=True) if c]
        size = sum(counts)
        require(size > 0, "empty product")

        def sample(x):
            return calc.product((((d*x-a)**2+h, c) for d, a, h, c in parts), False)

        if all(a >= 0 for _, a, _, _ in parts) or all(a <= 0 for _, a, _, _ in parts):
            # Every constituent has the same maximizing endpoint.
            end = -g if all(a >= 0 for _, a, _, _ in parts) else g
            require(supplied is None or supplied == end, "wrong common endpoint")
            lo, hi = self.endpoints(counts)
            return lo, hi, end, 1

        best = (0, 0)
        witness = None
        target = (0, 0)

        def update(x, value):
            nonlocal best, witness, target
            if larger(value, best):
                if supplied is not None and witness is not None:
                    require(not larger(value, target), "higher point contradicts witness")
                    return
                best = value
                witness = x
                target = (value[0]*((1 << self.test_bits)+1), value[1]-self.test_bits)

        if supplied is not None:
            require(type(supplied) is int and -g <= supplied <= g, "bad witness")
            update(supplied, sample(supplied))
            require(best[0] > 0, "witness at a zero")
        else:
            for x in (-g, 0, g, g//4):
                update(x, sample(x))

        todo = [(-g, g)]
        visits = 0
        while todo:
            left, right = todo.pop()
            visits += 1
            require(visits <= limit, "norm search budget exhausted")
            width = (right-left)//2
            require(width > 0, "norm precision budget exhausted")
            mid = left+width
            scales = []
            lsum = rsum = 0
            raw = True
            for d, a, h, c in parts:
                u = d*mid-a
                v = d*width
                q = u*u+h
                factor = max(q, v*v)
                raw &= q == factor
                scales.append((factor, c))
                mult = c << calc.precision
                lsum += (((u-v)**2+h)*mult+factor-1)//factor
                rsum += (((u+v)**2+h)*mult+factor-1)//factor
            if raw and supplied is None:
                update(mid, calc.product(scales, False))
            # Weighted AM-GM. The arithmetic mean of the scaled quadratics
            # is convex. Its maximum on the whole cell is at an endpoint.
            avg = (max(lsum, rsum)+size-1)//size
            upper = calc.multiply(calc.product(scales, True),
                                  calc.power(avg, -calc.precision, size, True), True)
            if not larger(upper, target):
                continue
            halves = [(left, mid), (mid, right)]
            todo.extend(halves if rsum >= lsum else reversed(halves))
        require(witness is not None, "no positive witness")
        return best, target, witness, visits
