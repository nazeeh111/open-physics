"""Rigorous intervals for Theorem 3.1, using only integers and rational arithmetic.

Run with Python 3.11+. No cost.py import, NumPy, libm logarithms or optimizer.
The proof of the Pauli matching reduction is in the paper. This script
certifies the scalar values and the indicated table rounding, not the theorem.

Let W=m^2, n=floor(m/2), p_j=[W-(m-4j)^2]/g with g the gcd of
the nonzero differences. Substituting x=exp(-lambda*g/W), the price in bits
is the supremum of n + (u log x - log P(x))/log 2 on 0 < x <= 1, where
P(x)=sum binom(n,j) x^p_j and u=W(1-w)/g. The unique interior maximizer
satisfies xP'(x)/P(x)=u. Its left side has derivative Var(p_j)/x > 0.
All powers and logarithms below use directed rounding at a dyadic scale.
"""

from argparse import ArgumentParser
from csv import DictReader
from fractions import Fraction
from functools import cache
from math import comb, gcd, isqrt
from pathlib import Path


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def up_div(a, b):
    return -(-a // b)


def log_series(num, den, bits):
    """Return integer bounds on 2^bits log(num/den), 1 <= num/den <= 2."""
    require(0 < den <= num <= 2 * den, "log series range")
    q = 1 << bits
    a, b = num - den, num + den
    low = a * q // b
    high = up_div(a * q, b)
    z2_low = (low * low) >> bits
    z2_high = up_div(high * high, q)
    lower = upper = 0
    terms = bits // 3 + 3
    for j in range(terms):
        lower += low // (2 * j + 1)
        upper += up_div(high, 2 * j + 1)
        low = (low * z2_low) >> bits
        high = up_div(high * z2_high, q)
    # For z=(num-den)/(num+den) <= 1/3, the omitted tail after
    # 2 sum_{j=0}^{N-1} z^(2j+1)/(2j+1) is <= (9/4) z^(2N+1).
    return 2 * lower, 2 * upper + up_div(9 * high, 4)


@cache
def log_two(bits):
    return log_series(2, 1, bits)


def log_at(num, den, bits):
    """Binary normalization followed by the monotone log series."""
    require(num > 0 and den > 0, "positive log argument")
    exponent = num.bit_length() - den.bit_length()
    if exponent > 0:
        den <<= exponent
    else:
        num <<= -exponent
    if num < den:
        num <<= 1
        exponent -= 1
    a, b = log_series(num, den, bits)
    l, h = log_two(bits)
    return a + exponent * (l if exponent >= 0 else h), b + exponent * (
        h if exponent >= 0 else l
    )


@cache
def terms_for(m):
    n = m // 2
    gaps = [m * m - (m - 4 * j) ** 2 for j in range(n + 1)]
    g = gcd(*gaps) or 1
    values = {}
    for j, d in enumerate(gaps):
        values[d // g] = values.get(d // g, 0) + comb(n, j)
    return g, tuple(sorted(values.items()))


def polynomials(x, bits, terms):
    """Enclose 2^bits times P and xP' at the exact point x/2^bits."""
    q = 1 << bits
    squares = []
    a = b = x
    for _ in range(terms[-1][0].bit_length()):
        squares.append((a, b))
        a = a * a >> bits
        b = up_div(b * b, q)
    p_lo = p_hi = d_lo = d_hi = 0
    for power, coeff in terms:
        e = power
        lo = hi = q
        while e:
            bit = e & -e
            left, right = squares[bit.bit_length() - 1]
            lo = lo * left >> bits
            hi = up_div(hi * right, q)
            e -= bit
        p_lo += coeff * lo
        p_hi += coeff * hi
        d_lo += coeff * power * lo
        d_hi += coeff * power * hi
    return p_lo, p_hi, d_lo, d_hi


def bracket(m, target, digits=15):
    """Return a proven enclosing pair of Fractions and bound its width."""
    if not 2 <= m <= 1024 or not 1 <= digits <= 75:
        raise ValueError("Choose 2 through 1024 edges and 1 through 75 decimal places.")
    n = m // 2
    full = (m - 1) // 2
    floor = Fraction(m + 2 * n, m * m)
    steps = 4 * digits + 64
    bits = n + 2 * steps + 72
    q = 1 << bits
    if target == "benchmark":
        root = isqrt((2 * q * q) // m)
        lo, hi = Fraction(root, q), Fraction(root + (root * root * m != 2 * q * q), q)
    else:
        lo = hi = Fraction(target)
    require(0 <= lo <= hi <= 1, "target range")
    if hi <= floor:
        return Fraction(0), Fraction(0)
    if lo == 1:
        return Fraction(full), Fraction(full)
    require(floor < lo <= hi < 1, "uncertain endpoint")
    g, terms = terms_for(m)
    u0 = (1 - hi) * m * m / g
    u1 = (1 - lo) * m * m / g
    # Close to full power the root can be poorly conditioned. Use the
    # chord to the full-power point at the other end, and a direct trial
    # x=2^-t here. Then P(x)-P(0) <= 2^(n-t*p_min) and log2(1+y) <= 2y.
    tolerance = Fraction(1, 10**digits)
    chord = full * (hi - floor) / (1 - floor)
    if chord <= tolerance:
        return Fraction(0), chord
    t = up_div(n + steps, terms[1][0])
    loss = t * u1 + Fraction(2, 1 << steps)
    if loss <= tolerance:
        return full - loss, Fraction(full)

    def compare(x):
        pl, ph, dl, dh = polynomials(x, bits, terms)
        if dh * u0.denominator < pl * u0.numerator:
            return -1
        if dl * u1.denominator > ph * u1.numerator:
            return 1
        return 0

    left, right = 0, q
    for _ in range(steps):
        mid = (left + right) // 2
        comparison = compare(mid)
        if comparison < 0:
            left = mid
        elif comparison > 0:
            right = mid
        else:
            # A dyadic bisection point may itself be the root. Confirm
            # the signs at two strictly separated neighbours instead.
            delta = min((right - left) // 4, 1 << (bits - steps))
            if compare(mid - delta) < 0 and compare(mid + delta) > 0:
                left, right = mid - delta, mid + delta
                break
            raise ArithmeticError(
                "Insufficient precision to locate the stationary point"
            )
    require(left > 0 and right <= q, "increase the bisection depth for this target")
    # Monotonicity of log and P gives enclosing bounds on the objective
    # for every admissible u and every x in the root bracket.
    p_min = polynomials(left, bits, terms)[0]
    p_max = polynomials(right, bits, terms)[1]
    a = u1 * log_at(left, q, bits)[0] - log_at(p_max, q, bits)[1]
    b = u0 * min(0, log_at(right, q, bits)[1]) - log_at(p_min, q, bits)[0]
    lower, upper = log_two(bits)
    l = max(Fraction(0), n + a / (lower if a < 0 else upper))
    h = min(Fraction(full), n + b / (upper if b < 0 else lower))
    require(l <= h and h - l <= Fraction(1, 10**digits), ("precision", m, target))
    return l, h


def decimal_bounds(bounds, digits):
    l, h = bounds
    scale = 10**digits
    x = l * scale
    y = h * scale

    def fmt(z):
        integer, frac = divmod(z, scale)
        return f"{integer}.{frac:0{digits}d}"

    return fmt(x.numerator // x.denominator), fmt(up_div(y.numerator, y.denominator))


def check(path):
    count = 0
    with path.open() as f:
        for row in DictReader(f):
            m = int(row["m"])
            target = {
                "benchmark": "benchmark",
                "product": Fraction(m + 2 * (m // 2), m * m),
                "quarter": Fraction(1, 4),
                "half": Fraction(1, 2),
                "full": 1,
            }[row["target"]]
            lo, hi = bracket(m, target, 12)
            for label in ("lower_bits", "upper_bits"):
                v = Fraction(row[label])
                require(
                    v - Fraction(1, 2 * 10**8) < lo <= hi < v + Fraction(1, 2 * 10**8),
                    (label, m, target, decimal_bounds((lo, hi), 14), v),
                )
            count += 1
    require(count == 95, "table length")
    # Test vanishing deficits at both ends with exact rational data.
    for m in (3, 4, 17, 32):
        eps = Fraction(1, 10**200)
        full = (m - 1) // 2
        floor = Fraction(m + 2 * (m // 2), m * m)
        near = bracket(m, 1 - eps)
        require(near[0] < near[1] == full, "full-power trial")
        near = bracket(m, floor + eps)
        require(near[1] > near[0] == 0, "product chord")
    # Invert the m=32 price at four bits by monotonicity.
    require(bracket(32, Fraction("0.45391891105"))[1] < 4, "inverse left")
    require(bracket(32, Fraction("0.45391891115"))[0] > 4, "inverse right")
    for m in (4, 6, 15, 32):
        # Check one exactly located stationary point x=1/2.
        g, terms = terms_for(m)
        p = sum(Fraction(c, 2**e) for e, c in terms)
        d = sum(Fraction(c * e, 2**e) for e, c in terms)
        lo, hi = bracket(m, 1 - g * d / (p * m * m))
        require(lo <= hi, "dyadic")
    print(
        f"All {count} minimum relative-entropy cells round correctly, including irrational benchmarks."
    )
    print(
        "At four bits, m=32, the optimal fraction is strictly between 0.45391891105 and 0.45391891115."
    )


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    ap.add_argument(
        "--csv", type=Path, default=Path(__file__).with_name("examples.csv")
    )
    ap.add_argument("--m", type=int, default=32)
    ap.add_argument(
        "--target",
        default="benchmark",
        help="benchmark or an exact decimal/rational number",
    )
    ap.add_argument("--digits", type=int, default=24)
    args = ap.parse_args()
    if args.check:
        check(args.csv)
    else:
        lo, hi = decimal_bounds(bracket(args.m, args.target, args.digits), args.digits)
        print(
            f"m={args.m}, target {args.target}, certified minimum in [{lo}, {hi}] bits."
        )
