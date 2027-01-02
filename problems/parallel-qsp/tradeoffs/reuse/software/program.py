"""Bound the scalar small-budget objective by a rational geometric grid.

The returned bounds concern Phi, not the unknown exact extremal loss.
The grid ratio is 1 + 1/resolution. Its unrounded error is at most the
maximum purchase count times the natural log of that ratio.
"""
import argparse
from fractions import Fraction as Q
from math import isqrt
from threshold import log_interval

UNIT = 10**20


def price(d, q, p, u, resolution=8):
    """Return (lower bound, upper bound, best indices, number of grid trials).

    The best indices are (large multiplier exponent, full purchases,
    partial exponent). Partial exponent zero means no partial purchase.
    """
    if any(type(i) is not int or i < 1 for i in (d, q, p, resolution)):
        raise ValueError("d, q, p and resolution must be positive integers")
    if isinstance(u, (float, bool)):
        raise ValueError("Use a positive rational budget")
    u = Q(u)
    if not (2*p <= d and 0 < u <= p):
        raise ValueError("Require p <= d/2 and 0 < u <= p")
    n, bound = d*q, min(p, (9*u)//1)
    factor = 4*(1-Q(p, d))**2*p/(1-Q(p, n))
    r = 1+Q(1, resolution)
    a, b = log_interval(r)
    down, up = (UNIT*a)//1, -((-UNIT*b)//1)
    low, high, witness, trials = -1, 0, None, 0

    def visit(j, full, partial, energy):
        nonlocal low, high, witness, trials
        term = factor*energy
        base = isqrt((UNIT*UNIT*term)//1)
        number = j*full+partial
        if base+number*down > low:
            low, witness = base+number*down, (j, full, partial)
        high = max(high, base+1+number*up)
        trials += 1

    visit(0, 0, 0, u)
    M, costs = Q(1), [Q(0)]
    while bound:
        M *= r
        available = u-(u*(M-1))**2/n
        if p*M > d or available < 0:
            break
        j = len(costs)
        cost = (M/(2*M+1))**2
        costs.append(cost)
        # With zero full purchases and just one partial purchase,
        # decrease M to that partial multiplier. This preserves the
        # reward and frees drift budget. The smaller grid point was tested.
        for count in range(1, min(bound, available//cost)+1):
            left = available-count*cost
            visit(j, count, 0, left)
            if count < bound:
                for i in range(1, j):
                    if costs[i] > left:
                        break
                    visit(j, count, i, left-costs[i])
    return Q(low, UNIT), Q(high+bound*up, UNIT), witness, trials


def decimal(x, upper=False, digits=6):
    v = 10**digits
    z = -((-v*x)//1) if upper else (v*x)//1
    left, right = divmod(z, v)
    return f"{left}.{right:0{digits}d}"


def report(d, q, p, u, resolution):
    lo, hi, idx, trials = price(d, q, p, u, resolution)
    print(f"d={d} q={q} p={p} u={u} resolution={resolution}")
    print(f"Phi in [{decimal(lo)}, {decimal(hi,True)}]"
          f"  indices={idx}  candidates={trials}")


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--resolution", type=int, default=8)
    arg.add_argument("--case", nargs=4, metavar=("D", "Q", "P", "U"))
    options = arg.parse_args()
    if options.case:
        d, q, p, u = options.case
        report(int(d), int(q), int(p), Q(u), options.resolution)
    else:
        for j in (18, 36, 72, 144):
            report(2**j, 1, 1, Q(1,4), options.resolution)
        report(10**4, 80, 12, Q(9,10), options.resolution)


if __name__ == "__main__":
    main()
