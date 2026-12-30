"""A finite lower bound for arbitrary copy measurements.

The probabilities are rational approximations to points on the descending
side of the peak. The weights are a test prior, with no optimality assumed.
"""

from fractions import Fraction as Q

from row_mass import UNIT, require, strip, target

N = 1_692_800
WEIGHTS = (
    1192232,
    7393046,
    29627739,
    90528578,
    219669318,
    431211891,
    692373701,
    915443824,
    1000000000,
    902673252,
    671357543,
    408823186,
    201758042,
    79465395,
    24398822,
    5586067,
    814371,
)


def point(i):
    base = 10**15
    lo, hi = 98 * base // 100 - base // 100, 99 * base // 100
    want = Q(502, 1000) + (i - 8) * (Q(1, 50) + Q(1, 10**10))
    while lo + 1 < hi:
        m = (lo + hi) // 2
        if target(Q(m, base)) >= want:
            lo = m
        else:
            hi = m
    return Q(lo, base)


def lower(n=N, weights=WEIGHTS, verbose=False):
    require(type(n) is int and n > 2300, "copy count must exceed the strip radius")
    require(
        type(weights) in (tuple, list)
        and 2 <= len(weights) <= len(WEIGHTS)
        and all(type(w) is int and w > 0 for w in weights),
        "expected two to seventeen positive integer weights",
    )
    old = {}
    total = 0
    previous = Q(-1)
    least = Q(1)
    for i, w in enumerate(weights):
        p = point(i)
        value = target(p)
        require(value - previous > Q(1, 50), "targets must be more than 0.02 apart")
        least = min(least, value - previous)
        previous = value
        x = 1 - p
        start, lo, _, _, high_sum, _ = strip(n, x.numerator, x.denominator, 2300)
        new = {start + j: w * a * UNIT // high_sum for j, a in enumerate(lo)}
        overlap = sum(min(new[j], old.get(j, 0)) for j in new)
        if verbose:
            print(i, p, w, overlap, flush=True)
        total += overlap
        old = new
    return least, Q(total, UNIT * sum(weights))


if __name__ == "__main__":
    distance, risk = lower(verbose=True)
    print("Minimum target separation exceeds", int(distance * 10**13), "/ 10^13")
    print("Weighted error at", N, "copies is at least", risk)
    print("Lower endpoint times 10^10 rounded down", int(risk * 10**10))
    require(risk > Q(1, 20), "strict minimax exclusion")
