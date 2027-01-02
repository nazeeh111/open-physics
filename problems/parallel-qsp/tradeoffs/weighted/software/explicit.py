"""An explicit Jacobi polynomial giving a uniform factor-three approximation."""
import argparse
from fractions import Fraction as Q
from math import comb

from check import BASE, UNIT, power, require, show_bounds, winner


def jacobi_threshold(n, r):
    """Enclose 169 B^(2n) = 100 r T_r(B)^2 with a dyadic rational bracket."""
    coeff = [comb(2*n-r, k)*comb(r, k)*BASE**(r-k) for k in range(r+1)]

    def sign(x):
        # Horner evaluation of BASE^r T_r(x/BASE).
        t = 0
        for c in reversed(coeff):
            t = t*(BASE+x)+c
        rhs = 100*r*(t*UNIT)**2
        # Both comparisons remain independent of the weighted search.
        if (13*power(x, BASE, n, True)*BASE**r)**2 < rhs:
            return -1
        if (13*power(x, BASE, n, False)*BASE**r)**2 > rhs:
            return 1
        raise ArithmeticError("scalar comparison unresolved")

    low = BASE
    high = BASE + (r*((n//r).bit_length()+6)*BASE+n-1)//n
    require(sign(low) < 0 < sign(high), "invalid initial bracket")
    while high-low > 1:
        middle = (low+high)//2
        if sign(middle) < 0:
            low = middle
        else:
            high = middle
    return low, high


def evaluate(d, q):
    require(2 <= d <= 128 and q >= 512 and d*q <= 2**42, "unsupported search")
    result = []
    for r in range(1, d//2+1):
        lo, hi = jacobi_threshold(d*q, r)
        a = power(lo, BASE, q*(d-r), False)
        b = power(hi, BASE, q*(d-r), True)
        require(a > UNIT and 0 <= b-a <= a//2**60, "wide Jacobi price")
        result.append(((a, b), lo))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int)
    parser.add_argument("q", type=int)
    args = parser.parse_args()
    results = evaluate(args.d, args.q)
    r, (lower, upper) = winner([value for value, _ in results])
    print("Best explicit count", r)
    print("Lower witness B", Q(results[r-1][1], BASE))
    print("Jacobi price", show_bounds(Q(lower, UNIT), Q(upper, UNIT), 10))
    print("Weighted optimum is between the lower endpoint and three times the upper.")


if __name__ == "__main__":
    main()
