"""Exact checks on the sorted three-site example and its extremizers.

Use bisection on the scalar equations. For each test polynomial, calculate
continuous norms separately by direct critical-point isolation, without
using the maximizing-case reduction.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path


def need(test, *data):
    if not test:
        raise ArithmeticError(data)


def enclose(fn, bits=110):
    """Unique interior zero, positive below and negative above."""
    lo, hi = Q(0), Q(1)
    for _ in range(bits):
        x = (lo + hi) / 2
        y = fn(x)
        if not y:
            return x, x
        if y > 0:
            lo = x
        else:
            hi = x
    need(lo > 0 and hi < 1 and fn(lo) > 0 > fn(hi), "root bracket")
    return lo, hi


def midpoint(band):
    return sum(band) / 2


def equations(q):
    p = Q((q - 1) ** (q - 1), q**q)
    u, U = enclose(lambda t: 1 - t - p * t**q)
    z, Z = enclose(lambda t: p - t ** (q - 1) * (1 + t))

    def critical(w):
        return enclose(lambda t: -q * t * t + (q - 1) * (1 - w) * t + (q - 2) * w)

    # By the log derivative, t at a maximum decreases with z.
    t, T = critical(Z)[0], critical(z)[1]
    need(Q(q - 2, q - 1) < t <= T < Q(q - 1, q), "critical interval")
    c = t ** (q - 2) * (1 - T) * (t + z) / (p * (1 + U * Z))
    C = T ** (q - 2) * (1 - t) * (T + Z) / (p * (1 + u * z))
    # Independent shape check from the exact two-site equation.
    s, S = u * z, U * Z

    def shape(y):
        # Remove all integer denominators before the large powers.
        a, b = y.numerator, y.denominator
        h = a ** (q - 1) * (a + b) * (b ** (q - 1) + a ** (q - 1)) ** (q - 1) * b ** (q - 1)
        return p.denominator * h - p.numerator * (b**q - a**q) ** q

    need(shape(s) <= 0 <= shape(S), "two-site parameter")
    need(1 < c <= C < 1 / S <= 1 / s < 6, "loss order")
    need(max(C - c, 1 / s - 1 / S) < Q(1, 2**82), "precision")
    return (u, U), (s, S), (c, C)


def critical_points(factors):
    yield Q(-1), Q(-1)
    yield Q(1), Q(1)
    n = sum(d for a, d in factors)
    if len(factors) == 1:
        return
    if len(factors) == 2:
        (x, a), (y, b) = factors
        p = (a * y + b * x) / n
        if -1 < p < 1:
            yield p, p
        return
    (x, a), (y, b), (z, c) = factors
    v = a * (y + z) + b * (x + z) + c * (x + y)
    w = a * y * z + b * x * z + c * x * y
    disc = v * v - 4 * n * w
    need(disc > 0, "two real roots")
    scale = 1 << 150
    j = isqrt(disc.numerator * scale**2 // disc.denominator)
    l, r = Q(j, scale), Q(j + 1, scale)
    need(l * l <= disc < r * r, "radical")
    for a, b in ((v - r, v - l), (v + l, v + r)):
        left, right = max(Q(-1), a / (2 * n)), min(Q(1), b / (2 * n))
        if left <= right:
            yield left, right


def norm(factors):
    factors = [(Q(a), d) for a, d in factors if d]
    down = up = Q(0)
    for l, h in critical_points(factors):
        lo = hi = Q(1)
        for a, d in factors:
            lo *= max(a - h, l - a, Q(0)) ** d
            hi *= max(abs(l - a), abs(h - a)) ** d
        down = max(down, lo)
        up = max(up, hi)
    need(0 < down <= up, "nonzero norm")
    return down, up


def comparison(q, alpha, beta, gamma):
    # Drop k-2 common full rows. Sites need not be sorted in this routine.
    a, A = norm([(beta, q)])
    j, J = norm([(alpha, 1), (beta, q - 2), (gamma, 1)])
    b, B = norm([(alpha, 1), (beta, q - 1)])
    d, D = norm([(beta, q - 1), (gamma, 1)])
    return a * j / (B * D), A * J / (b * d)


def near(first, second):
    need(max(first + second) - min(first + second) < Q(1, 2**72), "missed optimizer")


def separation(q, s, S):
    # Square the defining equation. Both sides are nonnegative.
    c2 = Q(4 * (q - 2) ** (q - 2), q**q)
    h, H = enclose(lambda x: (1 - x * x) ** 2 - c2 * x ** (2 * q))
    low, high = (1 + h) / (1 - h), (1 + H) / (1 - H)
    m = (h + H) / 2
    a, b = comparison(q, -m, 0, m)
    near((1 / b, 1 / a), (low, high))
    need(1 < low < high < 1 / S**q, "unknown-order comparison")
    if q == 2:
        near((low, high), (1 / S, 1 / s))
    else:
        need(1 / s < low, "ordered comparison")
    return low, high


def mixed(joining, splitting, power):
    # Enclose the chance of joining and the corresponding minimax loss.
    a, b = (x**power - 1 for x in joining)
    c, d = (x**power - 1 for x in splitting)
    p, P = c / (b + c), d / (a + d)
    y, Y = 1 + a * c / (a + c), 1 + b * d / (b + d)
    need(0 < p <= P < 1 and 1 < y <= Y < 1 + min(a, c), "mixed loss")
    need(max(P - p, (Y - y) / y) < Q(1, 2**70), "accuracy of the mixture")
    return (p, P), (y, Y)


def rounded(interval):
    a, b = [round(t * 100000) for t in interval]
    need(a == b, "ambiguous display")
    return f"{a // 100000}.{a % 100000:05d}"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--table", action="store_true", help="print the certified six-row table"
    )
    parser.add_argument(
        "--mix", action="store_true", help="print optimal random choices with counts alone"
    )
    opt = parser.parse_args()
    if opt.mix and opt.table:
        parser.error("choose either --mix or --table")
    if opt.mix:
        print("q  probability_of_joining  worst_expected_ratio")
    table = []
    tested = 0
    for q in (*range(2, 13), 16, 23, 32, 64):
        pair, (s, S), (c, C) = equations(q)
        loss = separation(q, s, S)
        ordered, blind = (1 / S, 1 / s), (1 / S**q, 1 / s**q)
        for cond in ((c, C), ordered, blind):
            for power in (1, 2, 4):
                mixed(cond, loss, power)
        pi, ratio = mixed(blind, loss, 1)
        if opt.mix:
            print(q, rounded(pi), rounded(ratio))
        r = midpoint((s, S))
        beta = (1 - r) / (1 + r)
        alpha = beta - (1 + beta) * midpoint(pair)
        need(-1 < alpha < beta < 1, "site order")
        near(comparison(q, alpha, beta, 1), (c, C))
        near(comparison(q, alpha, beta, 2**128), (1 / S, 1 / s))
        near(comparison(q, alpha, beta, alpha + Q(1, 2**128)), (1 / S**q, 1 / s**q))
        if q <= 12:
            for x, y, z in combinations(range(-4, 5), 3):
                l, h = comparison(q, Q(x, 4), Q(y, 4), Q(z, 4))
                need(h <= c, "internal upper", q, x, y, z)
                tested += 1
            for x, y, z in combinations(range(-4, 5), 3):
                l, h = comparison(q, Q(x, 2), Q(y, 2), Q(z, 2))
                need(h <= 1 / S, "unrestricted upper", q, x, y, z)
                tested += 1
        if q >= 3:
            l, h = comparison(q, -1, 0, 1)
            need(1 / h >= 6, "separation loss")
        else:
            t = Q(isqrt(1 << 219), 1 << 110)
            l, h = comparison(q, -t, 0, t)
            near((1 / h, 1 / l), (1 / S, 1 / s))
        if q in (2, 4, 8, 16, 32, 64):
            vals = (
                str(q),
                rounded((c, C)),
                rounded((1 / S, 1 / s)),
                rounded(blind),
                rounded(loss),
            )
            table.append(" & ".join(vals) + r"\\")
            if q == 16:
                sample = vals, rounded(pi), rounded(ratio)
    if opt.mix:
        return
    packed = "\n".join(table) + "\n\\bottomrule\n"
    if opt.table:
        print(packed, end="")
        return
    m = Path(__file__).resolve().parent.parent
    tex = m.parent if m.name == "anc" else m
    need(
        packed == (tex / "order-table.tex").read_text(encoding="utf8"),
        "mismatch with the printed table",
    )
    values, probability, expected = sample
    paper = (tex / "boundary.tex").read_text(encoding="utf8")
    readme = (m / "README.md").read_text(encoding="utf8")
    for term in (probability, expected, values[-1], values[2]):
        need(term in paper and term in readme, ("example mismatch", term))
    for term in values[1:4]:
        need(f"| {term} | {values[-1]} |" in readme, ("readme example", term))
    print("All six rows, the example, and 135 interval tests of optimal mixing passed.")
    print(tested, "strict upper checks and 60 extremizer comparisons passed")


if __name__ == "__main__":
    main()
