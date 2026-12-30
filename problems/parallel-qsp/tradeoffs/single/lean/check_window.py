"""Check the sharp row and table inequalities on exact rational examples."""

from fractions import Fraction as F
from itertools import product
from math import isqrt, prod


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def weight(q, a, b, x):
    return x ** (2 * (q - a - b)) * (1 - x) ** (2 * a) * (1 + x) ** (2 * b)


def cap(q, t):
    return F(q - t, q) ** (q - t) * F(t, q) ** t


def probe(q, a, b):
    """Attained lower bound on M, using a stationary point rounded down."""
    if (a, b) == (1, 1):
        return cap(q, 2)
    if a > b:
        return probe(q, b, a)
    # On the larger half of the symmetric interval, the log derivative
    # has numerator q-a-b + (b-a)x - q x^2. Include both endpoints.
    discr = (b - a) ** 2 + 4 * q * (q - a - b)
    unit = 1 << 64
    t = F(unit * (b - a) + isqrt(discr * unit * unit), 2 * q * unit)
    return max(weight(q, a, b, x) for x in (F(0), t, F(1)))


def reserve(q):
    return F(4) if q == 2 else F(5, 3) if q == 3 else min(F(3, 2), F(q - 1, q - 2) ** 2)


def exponents(m, q):
    return [(a, b) for a, b in product(range(m + 1), repeat=2) if a + b <= q]


def tables(m, q):
    """Enumerate count multisets without expanding ordered permutations."""
    choices = exponents(m, q)

    def walk(n, a, b, first):
        if n == 0:
            if a == b == 0:
                yield ()
            return
        for j in range(first, len(choices)):
            u, v = choices[j]
            if u <= a and v <= b and a + b - u - v <= q * (n - 1):
                for tail in walk(n - 1, a - u, b - v, j):
                    yield ((u, v),) + tail

    yield from walk(2 * m, m, m, 0)


def means(q, m, x):
    y = 1 - x
    return {
        (a, b): x * weight(q, a, b, x) + y * weight(q, a, b, F(0) if q == 2 else y)
        for a, b in exponents(m, q)
    }


def run():
    row_count = tables_checked = common = 0
    for q in range(2, 33):
        for a, b in exponents(q, q):
            defects = 0 if a == b == 1 else a + b
            require(
                probe(q, a, b) ** 2 >= cap(q, 2) ** (a + b) * (4 * reserve(q)) ** defects,
                (q, a, b),
            )
            row_count += 1
    for q in (2, 3, 4, 5, 8, 12, 16):
        prices = {ab: probe(q, *ab) for ab in exponents(4, q)}
        X = (F(3, 5), F(4, 5), F(22, 25) if q == 2 else F(99, 100))
        averages = [means(q, 4, x) for x in X]
        for x, l in zip(X, averages, strict=True):
            require(
                l[0, 0] * l[1, 1]
                <= reserve(q) * x**2 * weight(q, 0, 0, x) * weight(q, 1, 1, x),
                (q, x),
            )
        for m in (1, 2, 3, 4):
            for rows in tables(m, q):
                r = m - rows.count((1, 1))
                require(sum(a + b for a, b in rows if (a, b) != (1, 1)) == 2 * r, rows)
                cost = prod(prices[ab] for ab in rows)
                best = cap(q, 2) ** m
                require(cost >= best * (4 * reserve(q)) ** r, rows)
                tables_checked += 1
                for l in averages:
                    require(
                        cost * prod(l[ab] for ab in rows)
                        >= best * (l[0, 0] * l[1, 1]) ** m * 4**r,
                        (q, rows),
                    )
                    common += 1
    print(row_count, "row checks")
    print(tables_checked, "table checks")
    print(common, "direct second moment checks")
    for n in (1, 2, 8, 64, 512):
        for x in (F(3, 5), F(4, 5), F(22, 25)):
            y = (1 - x) / n
            s5 = x**5 + n * y**5
            s3 = x**3 + n * y**3
            require(s5**3 < s3**5, (n, x))
            for a, b in exponents(2, 2):
                fx, fy = weight(2, a, b, x), weight(2, a, b, y)
                left = x * fx + n * y * fy
                require(left == x * fx + (1 - x) * fy, (x, y, n))
    print("degree two finite-tail checks passed")
    print("q  lower  upper bound for the k=4 worst moment ratio (decimal display)")
    for q in (8, 12, 25, 50, 100, 500, 1000):
        peak = cap(q, 4) / cap(q, 2) ** 2
        small = F(3, 5) ** (6 * q) / (F(4, 5) ** (8 * q - 4) * F(9, 25) ** 4)
        large = (1 + F(2, 3) ** (2 * q + 1)) * (1 + F(2, 3) ** (2 * q - 11))
        upper = peak * max(small, large)
        v = F(q - 2, q)
        require(peak * v**4 <= 16 and upper * v**6 <= 16, q)
        require(upper >= 16, q)
        rounded = (upper.numerator * 10**8 + upper.denominator - 1) // upper.denominator
        print(f"{q:>4}  16  {rounded // 10**8}.{rounded % 10**8:08d}")


if __name__ == "__main__":
    run()
