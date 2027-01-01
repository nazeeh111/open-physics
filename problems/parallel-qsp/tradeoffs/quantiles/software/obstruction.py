"""Certify a lower bound for the simple cut and an upper bound after one exchange."""

from math import isqrt

from assign import check, split


def balanced_product(values):
    parts = list(values)
    while len(parts) > 1:
        parts = [a * b for a, b in zip(parts[::2], parts[1::2])] + (
            [parts[-1]] if len(parts) % 2 else [])
    return parts[0]


def upper_on_middle(row, bound, cap):
    """Bound each distance on the entire segment, subdividing as needed."""
    stack = [(-bound, bound)]
    count = 0
    while stack:
        left, right = stack.pop()
        count += 1
        if balanced_product(max(right - x, x - left) for x in row) <= cap:
            continue
        check(right - left >= 2 and count < 500, "interior bound failed")
        middle = (left + right) // 2
        stack.extend([(left, middle), (middle, right)])
    return count


def fixed(millionths):
    a, b = divmod(millionths, 10**6)
    return f"{a}.{b:06d}"


def example(n, alpha):
    """Here n is the half-degree N of the article, and roots are in units 1/H."""
    check(n >= 16 and n % 4 == 0 and alpha in (4, 8), "case parameters")
    h = 8 * alpha * n**2
    unit = h**alpha // (2 * n)
    check(unit * (2 * n) == h**alpha, "integer grid")
    radii = []
    for i in range(1, n + 1):
        value = (2 * i - 1) * unit
        t = value - 1
        for _ in range(2 + int(alpha == 8)):
            t = isqrt(t)
        check(t**alpha < value <= (t + 1)**alpha, "root ceiling")
        radii.append(h - t - 1)
    bound = radii[0]
    marker = h - h // (n * n)
    radii[0] = marker
    check(all(u > v > 0 for u, v in zip(radii, radii[1:])), "distinct sites")
    sites = [-x for x in radii] + radii[::-1]
    first, second = split(sites, h, n)
    check(first[-1] == marker and second[0] == -marker and first[0] == -radii[1],
          "extreme choices")

    # The full norm is at most 2Z/N, and we use opposite endpoints for the factors.
    numerator = (n * balanced_product(h + x for x in first)
                 * balanced_product(h - x for x in second))
    denominator = 2 * h**2 * balanced_product(h**2 - x**2 for x in radii[1:])
    lower = numerator * 10**6 // denominator

    second[0], first[0] = first[0], second[0]
    check(sorted(first + second) == sites, "root preservation")
    # Near an end the matching marker and exponential contraction together cost
    # at most 1/N. The other child has no root on these endpoint segments.
    first_cap = (h // n) * max(
        balanced_product(abs(e * h - x) for x in first if x != e * marker)
        for e in (-1, 1))
    second_cap = max(balanced_product(abs(e * h - x) for x in second)
                     for e in (-1, 1))
    cells = (upper_on_middle(first, bound, first_cap)
             + upper_on_middle(second, bound, second_cap))
    # A lower bound on the full norm at x^2 = 1 - 1/N, using pairs.
    full = balanced_product(abs(h**2 - h**2 // n - x**2) for x in radii)
    upper = -((-first_cap * second_cap * 10**6) // full)
    check(upper < lower, "strict improvement")
    return fixed(lower), fixed(upper), cells


if __name__ == "__main__":
    for exponent in (4, 8):
        for half_degree in (128, 512, 2048, 8192):
            before, after, total = example(half_degree, exponent)
            print("alpha", exponent, "N", half_degree, "lower", before,
                  "upper", after, "cells", total, flush=True)
