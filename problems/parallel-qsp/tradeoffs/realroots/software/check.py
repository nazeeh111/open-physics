"""Deterministic checks for integer transfers and radial assignments.

Run with Python 3.12 or later. Uses only the standard library. The checks
exercise finite ingredients of the analytic proof, without asymptotic claims.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import accumulate, product
from math import log
from random import Random


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def radial_signs(slots, sides, q0, cutoff):
    """The terms are ordered from greater to smaller physical depth.

    Slots are increasing distances in integer ticks from the deep end.
    """
    n = len(slots)
    signs = [0] * n
    favorable = 2 * q0 - 1
    groups = defaultdict(list)
    for i in range(0, n - 1, 2):
        if slots[i + 1] - slots[i] > cutoff:
            signs[i], signs[i + 1] = favorable, -favorable
        else:
            groups[tuple(sides[i:i + 2])].append(i)
    for group in groups.values():
        for p in range(0, len(group), 2):
            block = sorted(group[p:p + 2], key=lambda i: slots[i] - slots[i + 1])
            for j, i in enumerate(block):
                signs[i] = favorable * (-1)**j
                signs[i + 1] = -signs[i]
    if n % 2:
        signs[-1] = favorable
    return signs


def check_radial(slots, sides, q0, width, cutoff):
    signs = radial_signs(slots, sides, q0, cutoff)
    q = q0
    total = 0
    start = 0
    highest = 0
    lowest_excess = 0
    for end, sign in zip([*slots, width], [*signs, 0], strict=True):
        total += (end - start) * q
        # The two extrema bound every subinterval, including partial pairs.
        highest = max(highest, total)
        lowest_excess = min(lowest_excess, total - end)
        require(highest - total <= 8 * cutoff, "negative radial area")
        require(total - end - lowest_excess <= 8 * cutoff, "excess radial area")
        if q0 == 0:
            require(q <= 1, "upper pointwise bound")
        else:
            require(q >= 0, "lower pointwise bound")
        q -= sign
        start = end
    require(q == (q0 ^ (len(slots) % 2)), "exit parity")
    long_count = sum(slots[i + 1] - slots[i] > cutoff
                     for i in range(0, len(slots) - 1, 2))
    for side in (0, 1):
        piece = [s for s, g in zip(signs, sides, strict=True) if g == side]
        for value in accumulate(piece):
            require(abs(value) <= long_count + 6, "physical side prefix")


def radial():
    total = 0
    rng = Random(193)
    for n in range(1, 11):
        for sides in product(range(2), repeat=n):
            slots = sorted(rng.choices(range(129), k=n))
            for q0 in (0, 1):
                check_radial(slots, sides, q0, 128, 7)
                total += 1
    for trial in range(2000):
        n = rng.randrange(1, 301)
        slots = sorted(rng.choices(range(4097), k=n))
        sides = [rng.randrange(2) for _ in range(n)]
        check_radial(slots, sides, trial % 2, 4096, 17)
        total += 1
    print("Integer radial assignments", total)


def contact_mean():
    # Quantize a constant offset on each successive active interval.
    # The local means, individual lengths and shifts use exact fractions.
    rng = Random(195)
    total = 0
    for _ in range(1000):
        running = F(0)
        for _ in range(64):
            m = F(rng.randrange(-8000, 8001), rng.randrange(1, 101))
            length = F(rng.randrange(1, 101), 100)
            shift = 2 * (m // 2)
            if running > 0 and m > shift:
                shift += 2
            after = m - shift
            require(shift % 2 == 0, "even shift")
            require(abs(after) <= 2 and after * running <= 0, "rounding direction")
            running += length * after
            require(abs(running) <= 2, "running integral")
            total += 1
    print("Rational contact updates", total)


def moments():
    # -a, 0, b are the two receivers and their source. These examples
    # deliberately include horizontal ratios far from symmetry.
    rng = Random(194)
    total = 0
    for _ in range(1500):
        a = rng.randint(100, 10000)
        b = rng.randint(100, 10000)
        m, Q = 500, 2000
        # Pigeonhole with exact integer remainders modulo a+b.
        multiple = next(i * m for i in range(1, Q + 1)
                        if min((m*i*b) % (a+b), (-m*i*b) % (a+b))*Q <= a+b)
        k = round(F(multiple*b, a+b))
        j = multiple-k
        require(min(k, j) > 0, "positive multiplicities")
        residual = abs(-k*a+j*b)
        require(residual*Q <= a+b, "integer moment")
        for x in (-a-1, -5*a, -100000, b+1, 5*b, 100000):
            value = 2*k*log(abs(1+a/x)) + 2*j*log(abs(1-b/x))
            upper = 2*residual/abs(x) - (k*a*a+j*b*b)/(abs(x)+max(a, b))**2
            require(value <= upper + 1e-6, "log curvature inequality")
            total += 1
    print("Transfer inequalities at real exterior points", total)


def quadratic():
    total = 0
    for alpha, beta, gamma, a, x in product(
            [F(-2, 3), F(0), F(4, 7), F(2)], range(-2, 3),
            range(4), range(-7, 8), [F(j, 6) for j in range(-6, 7)]):
        b2 = alpha*a*a + beta*a + gamma
        lam = 1 + alpha
        W = alpha*x*x + beta*x + lam*gamma - F(beta*beta, 4)
        if b2 >= 0 and W >= 0:
            t = lam*a + F(beta, 2)
            require(lam*((x-a)**2 + b2) == (x-t)**2 + W, "quadratic identity")
            total += 1
    print("Rational quadratic identities", total)


if __name__ == "__main__":
    radial()
    contact_mean()
    moments()
    quadratic()
