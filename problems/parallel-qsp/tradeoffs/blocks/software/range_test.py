"""Independent finite checks of the sharp character bound."""

from fractions import Fraction as Q
from math import comb

from collective import Block, beta
from range_bound import comparison


def need(x):
    if not x:
        raise ArithmeticError("range test failed")


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def cross(k, q, n):
    f = beta(k, q)
    block = Block(f, n)
    result = comparison(k, q, n)
    h = n - f.degree
    support = range(k, h + 2 * k + 1)

    # Alternating shifted binomial powers. This is independent of the recurrence.
    def coefficient(i):
        return sum((-1) ** t * comb(k, t) * choose(h + 2 * t, i) for t in range(k + 1))

    a = f.scale * max(Q(coefficient(i), comb(n, i)) for i in support)
    need(a == result.scalar)
    # The tuple returned by the algorithm scores correctly by the Frobenius formula.
    if result.witness:
        need(abs(block.score(result.witness)) == result.upper == result.lower)
    for j in {1, 2, k, k + 1, n // 3, n // 2}:
        need(abs(block.score((n - j, j))) <= result.upper)
    return result


def main():
    count = 0
    for q, k in ((9, 2), (9, 34), (9, 36), (10, 4), (16, 4)):
        N = k * (2 * q + 1)
        edge = q * (N - 2 * k) // 3
        for n in (N, N + 1, edge, edge + 1):
            report = cross(k, q, n)
            count += 1
            need(bool(report.witness) == (n <= edge))
            K = min(k, 4 * q - 2)
            sharp = 1 + Q(K, (2 * q - 1) * K + 1)
            need(report.upper <= sharp * report.scalar)
            if report.witness:
                need((report.upper == sharp * report.scalar) == (n == N and k <= 4 * q - 2))
    for bad in ((2, 8, 38), (1, 9, 38), (3, 9, 57), (2, 9, 37), (True, 9, 38), (2, 9, 38, 0)):
        try:
            comparison(*bad)
        except ValueError:
            continue
        raise ArithmeticError("invalid input accepted")
    print("Verified", count, "edge cases and the sharp constant at q=9, k=34.")


if __name__ == "__main__":
    main()
