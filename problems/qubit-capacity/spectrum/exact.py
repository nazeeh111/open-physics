"""Rational checks for the spectral formulas and the finite offset. Python 3.11+."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, factorial, isqrt, prod


if not __debug__:
    raise RuntimeError("The checks require assertions to be enabled.")


# All interval operations use rational endpoints. For logs, remove a power
# of two and enclose the mantissa between adjacent dyadics. On [1,2] the
# series for 2 atanh((x-1)/(x+1)) has ratio at most 1/9.
BITS = 132
SCALE = 1 << BITS


def dyadic(q):
    t = q.numerator * SCALE // q.denominator
    return Q(t, SCALE), Q(t + 1, SCALE)


def ln_mantissa(x):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    n = 49
    part = 2 * sum(z ** (2*i + 1) / (2*i + 1) for i in range(n))
    rem = 2 * z ** (2*n + 1) / ((2*n + 1) * (1 - z*z))
    return dyadic(part)[0], dyadic(part + rem)[1]


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, other):
        p = interval(other)
        return Interval(self.lo + p.lo, self.hi + p.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        p = interval(other)
        vals = [x*y for x in (self.lo, self.hi) for y in (p.lo, p.hi)]
        return Interval(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, other):
        p = interval(other)
        assert p.lo > 0
        return self * Interval(1/p.hi, 1/p.lo)


def interval(x):
    if isinstance(x, Interval):
        return x
    assert isinstance(x, (int, Q))
    return Interval(Q(x), Q(x))


LN2 = Interval(*ln_mantissa(Q(2)))


def ln_scalar(q):
    assert q > 0
    exponent = q.numerator.bit_length() - q.denominator.bit_length()
    x = q / Q(2)**exponent
    if x < 1:
        exponent -= 1
        x *= 2
    assert 1 <= x < 2
    low, high = dyadic(x)
    return exponent*LN2 + Interval(ln_mantissa(low)[0], ln_mantissa(high)[1])


def log2(value):
    x = interval(value)
    if x.lo == x.hi:
        return ln_scalar(x.lo)/LN2
    return Interval(ln_scalar(x.lo).lo, ln_scalar(x.hi).hi)/LN2


def root(value):
    x = interval(value)
    assert x.lo >= 0
    def down(q):
        return isqrt((q.numerator * SCALE**2) // q.denominator)
    return Interval(Q(down(x.lo), SCALE), Q(down(x.hi) + 1, SCALE))


def binary_entropy(x):
    return -x*log2(x) - (1-x)*log2(1-x)


def four_entropy(x):
    return binary_entropy(x) + (1-x)*log2(3)


def relative_entropy(p, x):
    return p*(log2(p)-log2(x)) + (1-p)*(log2(1-p)-log2(1-x))


def specht(shape):
    lengths = [n + len(shape) - i - 1 for i, n in enumerate(shape)]
    numerator = factorial(sum(shape)) * prod(
        x-y for i, x in enumerate(lengths) for y in lengths[i+1:])
    denominator = prod(factorial(y) for y in lengths)
    result, remainder = divmod(numerator, denominator)
    assert remainder == 0
    return result


def check(label, x, low, high):
    # Bounds are compared as decimal rationals, not floating-point values.
    assert Q(low) < x.lo <= x.hi < Q(high), label
    print(f"{label:36s}  ({low}, {high})")


def main():
    n, a = 60000, 4873
    m, p, t = n-4*a, 1-Q(3*a,n), 1-Q(4*a,n)
    assert p == Q(45381,60000) and 1-p == Q(4873,20000)
    assert t == Q(40508,60000)
    hp = four_entropy(p)
    check("Young dimension exponent", hp, "1.18723370891", "1.18723370892")
    check("Logarithmic negativity rate", 1-hp/2, "0.40638314554", "0.40638314555")
    check("Min-entropy rate", 2-hp, "0.81276629108", "0.81276629109")
    s1 = 2 - log2(p) - interval(2*(1-p))/LN2
    z = root(p) + root(3*(1-p))
    right = four_entropy(z*z/4)
    check("Entropy rate", s1, "1.69984880720", "1.69984880721")
    check("Limit from above", right, "1.22766276297", "1.22766276298")
    assert 2 > s1.hi and s1.lo > right.hi
    h_star = binary_entropy(Q(2*a,n))
    check("Two-half exponent", h_star, "0.64009921015", "0.64009921016")
    R = Q(1,10)
    assert R < min(hp.lo - 1, (1-h_star.hi)/2)
    check("Spurious collision gain, lower rate", 1-h_star-2*R, "0.15990078984", "0.15990078985")

    s = Q(351,1000)
    c = -2*relative_entropy(p, (1+3*s)/4)-log2((1+3*s*s)/2)
    slope = -log2((1-s*s)/(1+3*s*s))
    check("Intercept", c, "0.18655561290", "0.18655561292")
    check("Slope", slope, "0.64343970895", "0.64343970896")
    v = Q("0.03266")
    # These are the truncated lower endpoints printed in the paper.
    margin = Q("0.18655561290") + Q("0.64343970895")*v - binary_entropy(v)
    assert log2((1-v)/v).lo > slope.hi
    check("Weight exclusion margin", margin, "0.000009", "0.000010")
    assert Q(6*a,n) == Q("0.4873")

    u = root((1-t*t)/(1+3*t*t))
    kappa = -2*relative_entropy(p, (1+3*u)/4)-log2((1+3*u*u)/2)
    check("Collision offset per site", kappa, "0.103980455525", "0.103980455526")
    d = specht([n//2,n//2])
    f = specht([n-3*a,a,a,a])
    assert d == comb(n,n//2)//(n//2+1)
    w0 = Q(comb(m,m//2), 4**(m//2)*(m//2+1))
    assert w0 == Q(specht([m//2,m//2]), 2**m)
    log_c = log2(d) - n - log2(f) - log2(w0) + n*hp
    check("log2 C_n", log_c, "57.54625538", "57.54625540")
    check("Finite offset at 60000 sites", n*kappa - 2*log_c,
          "6123.7348207", "6123.7348208")
    # Trace norm cannot exceed the Hilbert--Schmidt ceiling.
    check("Finite log2 HS ceiling", log2(d)-log2(f)/2, "24389.05209", "24389.05210")
    print("All rational enclosures passed.")


if __name__ == "__main__":
    main()
