"""Independent rational checks. Fail also under -O."""

from fractions import Fraction as Q
from itertools import product


def require(value):
    if not value:
        raise ArithmeticError("identity failed")


# Directly enumerate unit disk points and the positive quadratic bound
# used in the contraction. Check the unsmoothed collar inequality for
# |1-z|^2 by the exact identity 1-2*Re(z)+|z|^2.
checks = 0
for n in range(1, 10):
    for x, y in product(range(-n, n + 1), repeat=2):
        if x * x + y * y > n * n:
            continue
        a, b = Q(x, n), Q(y, n)
        c = a * a + b * b
        for m in range(n + 1):
            r = Q(m, n)
            mod = (1 - r * a) ** 2 + (r * b) ** 2
            require(mod - r * ((1 - a) ** 2 + b * b) == (1 - r) * (1 - r * c) >= 0)
            require(mod >= (1 - r) ** 2)
            require(mod == 1 - 2 * r * a + r * r * c)
            checks += 1
print("Exact complex disk and expansion identities", checks)

# The residue transfer with arbitrary clipped degree and count errors.
checks = 0
for k in range(2, 20):
    for l in range(2, k + 1):
        for n in range(k, 4 * k):
            for M in {l * n // k, (l * n + k - 1) // k}:
                for X in range(n + 1):
                    for Y in {M * X // n, (M * X + n - 1) // n}:
                        require(abs(k * Y - l * X) <= 2 * k)
                        off = abs(k * (Y % l) - l * (X % k))
                        require(min(off, k * l - off) <= 2 * k)
                        checks += 1
print("Exact exhaustive count transfer", checks)

# Both compensated exchanges. Work in integral units of 1/(3*d).
checks = 0
for d in range(2, 320):
    for h in range(1, d):
        for m in {1, max(1, (2 * d + 3 * h) // (6 * h))}:
            knots = {0, h, d, min(d, m * h)}

            def charge(s, m=m, h=h):
                return 3 * (s - m * min(s, h))

            G = min(d - s + charge(s) for s in knots)
            L = max(max(0, charge(s)) - 2 * s for s in knots)
            require(G == d + (2 - 3 * m) * h)
            require(L == max(0, d - 3 * m * h))
            if m == 1:
                require(G - L == min(2 * h, d - h))
            if m == max(1, (2 * d + 3 * h) // (6 * h)):
                require(G - 2 * L == 2 * h - abs(d - 3 * m * h) > 0)
                require(2 * (G - 2 * L) >= min(h, 2 * (d - h)))
            checks += 1
print("Exact exchange comparisons", checks)
