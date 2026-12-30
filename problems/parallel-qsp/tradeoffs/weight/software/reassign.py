"""Exact endpoint checks for the linear common block in Section 7.4.

For each balanced split of B^2 U^(2M-1) V, place V on the right and
enumerate the number of copies of B on the left. This covers every
assignment up to swapping the bins. All real computations are rational.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import isqrt


def need(test, message):
    if not test:
        raise ArithmeticError(message)


def enclosure(q):
    """Outward enclosure of sqrt(q) with fifteen decimal places."""
    scale = 10**15
    lo = isqrt(scale * scale * q.numerator // q.denominator)
    hi = lo + (lo**2 * q.denominator < scale**2 * q.numerator)
    need(lo * lo <= scale * scale * q <= hi * hi, "rounding")

    def decimal(k):
        return f"{k // scale}.{k % scale:015d}"

    return f"[{decimal(lo)}, {decimal(hi)}]"


def analyze(M, eta, report=False):
    if type(M) is not int or M < 1 or type(eta) is not F or not (0 < eta <= F(1, 10**6)):
        raise ValueError("Use a positive integer M and rational 0 < eta <= 1/1000000.")
    u = 3 * eta / (2 * (M + 1))
    v = F(9, 10) * M * u
    beta = F(2 * M - 3, 16) * u
    height2 = F(9, 4)
    need(0 < abs(beta) < 1 and max(u, v) < 1 and u + v <= F(3, 2) * eta, "root positions")
    # A curvature bound throughout [-1,1]. Each U or V log modulus
    # contributes at least this positive term. Even two B's cannot
    # cancel it. With only copies of B the modulus is monotone.
    limit = (1 + max(u, v)) ** 2
    lower = (height2 - limit) / (height2 + limit) ** 2
    need(lower > 2 * beta**2 / (1 - abs(beta)) ** 2, "curvature")

    def norms2(counts):
        i, j, k = counts
        return tuple(
            ((x + u) ** 2 + height2) ** i
            * ((x - v) ** 2 + height2) ** j
            * (1 - beta * x) ** (2 * k)
            for x in (-1, 1)
        )

    total = (2 * M - 1, 1, 2)
    full = norms2(total)
    need(full[0] < full[1], "whole maximum")
    if report:
        print(f"M = {M}, eta = {eta}")
        print(f"U = x + {u} - 3i/2, V = x - {v} - 3i/2, B = 1 - ({beta}) x")
        print("The triples list multiplicities of (U, V, B).")
    costs = {}
    for b in range(3):
        first = (M + 1 - b, 0, b)
        second = tuple(x - y for x, y in zip(total, first))
        if min(second) < 0:
            continue
        need(sum(first) == sum(second) == M + 1, "balance")
        left, right = norms2(first), norms2(second)
        need(tuple(a * c for a, c in zip(left, right)) == full, "identity at endpoints")
        cost2 = max(left) * max(right) / max(full)
        costs[b] = cost2
        if report:
            print(f"{first} and {second}   cost {enclosure(cost2)}")
        if b == 1:
            need(left[0] < left[1] and right[0] > right[1], "prescribed peaks")
        if b == 2:
            need(left[0] < left[1] and right[0] < right[1], "free peaks")
    need(len(costs) == (2 if M == 1 else 3), "assignment count")
    need(min(costs.values()) == costs[2] == 1, "free optimum")
    # For 0<z<1, exp(z) <= (1-z)^(-1).
    need((1 - eta / 2) * costs[1] > 1, "prescribed log cost above eta/4")
    if report:
        print("One B on each side gives log cost above eta/4.")
        print("Two copies of B on the left give free optimum 1.")
    return costs


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=int, default=2)
    parser.add_argument("--eta", type=F, default=F(1, 10**6))
    parser.add_argument("--test", action="store_true", help="also check 96 rational instances")
    args = parser.parse_args()
    if args.pairs < 1 or not 0 < args.eta <= F(1, 10**6):
        parser.error("Use --pairs >= 1 and rational 0 < --eta <= 1/1000000.")
    analyze(args.pairs, args.eta, report=True)
    if args.test:
        for M in range(1, 33):
            for eta in (F(1, 10**6), F(7, 10**9), F(11, 10**22)):
                analyze(M, eta)
        print("96 endpoint instances verified.")
