"""Exact checks of the comparison constants in the fixed-width appendix."""

from fractions import Fraction as F


def check(x):
    if not x:
        raise ArithmeticError


checks = 0
for q in (3, 4, 5, 6, 7, 8, 16, 32, 64, 128, 256):
    d = F(2, q) ** 2 * F(q - 2, q) ** (q - 2)
    p = F(q - 1, q) ** (q - 1) / q
    c = min(F(3, 2), F(q - 1, q - 2) ** 2) if q > 3 else F(5, 3)
    H = (1 + F(2, 3) ** (2 * q + 1)) * (1 + F(2, 3) ** (2 * q - 5) * F(7, 8) ** 2)
    check(d / (4 * p * p) == F(q, q - 1) ** 2 * (1 - F(1, (q - 1) ** 2)) ** (q - 2))
    if q >= 7:
        check(c / H - 1 >= F(8, 5 * q + 1))
        check(H <= F(36, 35) ** 2)
        check(F(q, 4) ** 2 > F(16, 15) ** 2 * H**3)
        check(F(5, 4) ** 10 > F(16, 15) ** 2 * H**5)
    for m in range(2, 16):
        s = F(1, 4**m)
        j = m - m % 2
        # Lambda_m raised to j, keeping all powers integral.
        basej = (4**j - s) / (1 - s)
        delta0 = s * F(q - 1, q) ** (9 * m) if q >= 7 else F(0)
        check(delta0 <= s)
        for r in range(1, m + 1):
            # The odd-deficit case uses a row-count parity argument.
            if m % 2 and m == r and q >= 7:
                gamma = 4**r * F(16, 15)
            elif q == 3 and r == 1:
                gamma = 108 / H
            else:
                gamma = 4**r * ((1 + F(8, 5 * q + 1)) if q >= 7 else c / H) ** r
            check((gamma - delta0) ** j > basej**r * (1 - delta0) ** j)
            checks += 1
check(F(768, 715) > F(16, 15))
x = F(4, 5)
q2 = 256 * (x**5 + (1 - x) ** 5) * (x * (1 - x * x) ** 2 + (1 - x) * (1 - (1 - x) ** 2) ** 2)
check(q2 > 24)
print("ratio checks", checks, "q2 binary", q2)
