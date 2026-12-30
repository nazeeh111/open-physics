"""Check the four-slot budgets without Bernstein subdivision.

On binary spectra put t=x(1-x). In this variable all polynomials have
degree <=66. Use the sign variations of a transformed
derivative to certify uniqueness, then exact bisection and a slope bound.
"""

from fractions import Fraction as Q
from math import ceil, comb


def need(ok, what):
    if not ok:
        raise ArithmeticError(what)


def add(*pairs):
    result = [0] * max(len(p) for c, p in pairs)
    for factor, p in pairs:
        for i, v in enumerate(p):
            result[i] += factor * v
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result


def square(p):
    result = [0] * (2 * len(p) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(p):
            result[i + j] += a * b
    return result


def polynomials():
    # L_j(t) = x^j + (1-x)^j.
    terms = [[2], [1]]
    for _ in range(2, 133):
        terms.append(add((1, terms[-1]), (-1, [0] + terms[-2])))
    row_sum = add((1, terms[31]), (1, terms[33]))
    raw = square(add((1, square(row_sum)), (-4, square(terms[32]))))
    same = add(*[((-1) ** j * comb(4, j), terms[124 + 2 * j]) for j in range(5)])
    return raw, add((1, raw), (-1, same))


def transformed_signs(p):
    # t=y/(4+4y). Coefficients of (4+4y)^degree P(y/(4+4y)).
    degree = len(p) - 1
    signs = []
    for j in range(degree + 1):
        v = sum(p[i] * 4 ** (degree - i) * comb(degree - i, j - i) for i in range(j + 1))
        if v:
            signs.append(1 if v > 0 else -1)
    return signs


def scaled(p, num, bits):
    """Return 2^(bits*degree) P(num/2^bits) as an integer."""
    result = p[-1]
    for j, coeff in enumerate(reversed(p[:-1]), 1):
        result = result * num + (coeff << (bits * j))
    return result


def peak(p, positive, negative):
    derivative = [i * v for i, v in enumerate(p) if i]
    # Divide the transform by the highest power with positive coefficient.
    # The resulting function strictly decreases from +infinity to -infinity.
    need(
        transformed_signs(derivative) == [1] * positive + [-1] * negative,
        "wrong derivative sign blocks",
    )
    left = 0
    bits = 2
    for _ in range(384):
        mid = 2 * left + 1
        bits += 1
        left = mid if scaled(derivative, mid, bits) > 0 else mid - 1
    t = Q(left, 1 << bits)
    low = Q(scaled(p, left, bits), 1 << (bits * (len(p) - 1)))
    residual = Q(sum(abs(c) for c in derivative), 1 << bits)
    need(low > 0 and residual * 10**60 < low, "maximum not resolved")
    return t, low / 256, (low + residual) / 256


def log40():
    # log(40) = -5 log(1-1/2) - log(1-1/5).
    n = 96
    lo = sum(Q(5, j * 2**j) + Q(1, j * 5**j) for j in range(1, n + 1))
    hi = lo + (Q(5, 2**n) + Q(1, 4 * 5**n)) / (n + 1)
    return lo, hi


def main():
    A = (Q(4 * 16**16, 15**15)) ** 4
    raw, mixed = polynomials()
    need((len(raw), len(mixed)) == (65, 67), "unexpected degrees")
    _, s_min, s_max = peak(raw, 4, 57)
    location, m_min, m_max = peak(mixed, 18, 16)
    need(location > Q(4, 25), "cannot exclude x >= 4/5")
    need(Q(4, 5) ** 120 < Q(31, 33) ** 62 / 66**4, "insufficient matching range")
    b_min, b_max = A * m_min / 2, A * m_max / 2
    V_min, V_max = A * A * s_min, A * A * s_max
    need(
        Q("5.7763059111569740e-25") < b_min <= b_max < Q("5.7763059111569741e-25"), "ambiguity"
    )
    need(
        Q("710021708.182744257531604") < V_min <= V_max < Q("710021708.182744257531605"),
        "worst second moment",
    )
    eta = Q(1, 100)
    lo, hi = log40()
    least = ceil(2 * V_min * lo / eta**2)
    # Also allows the explicit enclosure slack used by bit_example.py.
    upper_v = V_max * (1 + Q(1, 10**24))
    upper_b = b_max * (1 + Q(1, 10**40))
    most = ceil(2 * upper_v * hi / (eta - upper_b) ** 2)
    need(least == most == 52_383_689_825_805, "sufficient ceiling")
    print("One positive-to-negative transition per derivative. Verified both maxima.")
    print("Both budgets", least, "trials and", 4 * least, "input copies")


if __name__ == "__main__":
    main()
