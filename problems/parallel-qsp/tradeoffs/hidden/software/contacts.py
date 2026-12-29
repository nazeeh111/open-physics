"""Rational enclosure of the two competing extrema at the endpoint threshold.

All comparisons use exact rationals. Decimal Newton iteration is only a
proposal for t, certified independently by the atanh bounds below.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache

P = 768
S = 1 << P


def check(flag, *args):
    if not flag:
        raise ArithmeticError(args)


def small_log(x):
    # 1<=x<=2, log x = 2*sum z^(2j+1)/(2j+1), z=(x-1)/(x+1).
    # Each floored fixed-point power underestimates by at most 2 units.
    # The omitted tail costs at most 2 units of the final scale.
    check(1 <= x <= 2)
    z = (x - 1) / (x + 1)
    a, b = z.numerator, z.denominator
    power = a * S // b
    n = P // 3 + 2
    total = 0
    for j in range(n):
        total += (2 * power) // (2 * j + 1)
        power = (power * a * a) // (b * b)
    return F(total, S), F(total + 5 * n + 2, S)


L2 = small_log(F(2))


@lru_cache(maxsize=None)
def log_bounds(x):
    check(x > 0)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    z = x / F(2) ** e
    if z < 1:
        e -= 1
        z *= 2
    lo, hi = small_log(z)
    return (lo + e * L2[0 if e >= 0 else 1], hi + e * L2[1 if e >= 0 else 0])


def t_bracket():
    with localcontext() as ctx:
        ctx.prec = 240
        y = Decimal("0.278")
        for _ in range(10):
            y -= (y.ln() + 1 + y) / (1 + 1 / y)
        b = int(y * (1 << 670))
    lower, upper = F(b, 1 << 670), F(b + 1, 1 << 670)
    check(log_bounds(lower)[1] + 1 + lower < 0 and log_bounds(upper)[0] + 1 + upper > 0)
    return lower, upper


def site(lo, hi, q):
    # tanh(d/2) map from d to z, including a rigorous unique rounded site.
    if hi < 0:
        return -site(-hi, -lo, q)
    check(0 <= lo <= hi <= F(1, 16))
    term = S
    lower = S
    n = P // 4 + 1
    for i in range(1, n + 1):
        term = (term * lo.numerator) // (lo.denominator * i)
        lower += term
    # The scaled Taylor term errors satisfy err_i <= err_{i-1}/16
    # + S*(hi-lo)+1, and the omitted tail has at most two units.
    upper = lower + 2 * n * (1 + ((hi - lo) * S).__ceil__()) + 2
    return rounded(F(S - upper, S + upper), F(S - lower, S + lower), q)


def rounded(a, b, q):
    d = q**6
    lo = (d * a + F(1, 2)).__floor__()
    hi = (d * b + F(1, 2)).__floor__()
    check(lo == hi)
    return F(lo, d)


def value(poles, lo, hi):
    # Enclose the log norm evaluated at some point in [lo,hi].
    lower, upper = 0, 0
    for z, m in poles:
        check(z < lo or z > hi)
        a, b = sorted((abs(lo - z), abs(hi - z)))
        lower += m * log_bounds(a)[0]
        upper += m * log_bounds(b)[1]
    return lower, upper


def row(z0, z1, z2, counts, location):
    # On [z0,1], each distance is at most its value at 1.
    # On [-1,z0] an ordinary row peaks at -1. For a row with a special
    # root, the only other candidate lies in the open gap (z2,z0).
    # Its log derivative decreases strictly from +infinity to -infinity.
    poles = [(z, m) for z, m in zip((z0, z1, z2), counts) if m]
    check(-1 < z2 < z0 < 0 < z1 < F(1, 3))
    check(2 * z1 - z0 <= 1 and min(counts[:2]) > 0 and counts[2] in (0, 1))
    out = [value(poles, F(h), F(h)) for h in (-1, 1)]
    if counts[2]:
        l, h = z2, z0
        for _ in range(320):
            x = (l + h) / 2
            a = sum(c / (x - z) for z, c in poles)
            if not a:
                l = h = x
                break
            if a > 0:
                l = x
            else:
                h = x
        out.append(value(poles, l, h))
    low = max(y[0] for y in out)
    high = max(y[1] for y in out)
    check(high - low < F(1, 1 << 148))
    if location is not None:
        check(out[location][0] > max(t[1] for j, t in enumerate(out) if j != location))
    return low, high


def sample(e, t0, t1):
    q = 12 * 2**e
    L0, L1 = log_bounds(F(2 * q))
    D0, D1 = L0 + 1 + t0, L1 + 1 + t1
    j0 = q // 2 - 1
    n = q // 12
    j = j0 + n
    C = 2 * n - F(7, 12)
    check(C == j - F((q - 1) * (q - 1 - j), q))
    a, b = D0 / C, D1 / C
    z0 = site(a * (q - 1 - j) / q, b * (q - 1 - j) / q, q)
    z1 = site(-b * (j + 1) / q, -a * (j + 1) / q, q)
    z2 = rounded(-1 + t0 / q, -1 + t1 / q, q)

    def both(y, init):
        regular = row(z0, z1, z2, (y + 1, q - y - 1, 0), 0 if init else None)
        special = row(z0, z1, z2, (q - y - 1, y, 1), 1 if init else 2)
        return tuple(x + y for x, y in zip(regular, special))

    p, qv = both(j0, True)
    r, s = both(j, False)
    low = (p - s - D1 / 2) / b
    high = (qv - r - D0 / 2) / a
    goal0 = F(7, 24) - (1 + t1) / 12
    goal1 = F(7, 24) - (1 + t0) / 12
    check(0 < low <= high < goal0 and goal1 < 1)
    check(high - low < F(1, 10**22))
    print(
        "q=12*2^",
        e,
        "lower enclosure scaled by 10^14",
        (low * 10**14).__floor__(),
        (high * 10**14).__ceil__(),
    )


if __name__ == "__main__":
    a, b = t_bracket()
    print("t scaled by 10^17", (a * 10**17).__floor__(), (b * 10**17).__ceil__())
    for e in (8, 12, 16, 24, 36, 48, 64):
        sample(e, a, b)
