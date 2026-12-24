#!/usr/bin/env python3
"""Exact two-type worst optimum for specified multiplicities. No root solver."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache


def deviations(r, s, k):
    """Return n*E and a minimizing list of integer bin counts."""
    if min(r, s, k) <= 0:
        raise ValueError("positive counts and threads required")
    n = r+s
    cap = (n+k-1)//k
    if k >= n:
        return r*s, ((1, 0),)*r+((0, 1),)*s+((0, 0),)*(k-n)
    if n % k == 0:
        u, b = divmod(r, k)
        return cap*b*(k-b), ((u+1, cap-u-1),)*b+((u, cap-u),)*(k-b)

    @lru_cache(None)
    def solve(x, y, slots):
        if slots == 1:
            return max(s*x-r*y, 0), ((x, y),)
        best = None
        need = max(0, x+y-(slots-1)*cap)
        for u in range(min(x, cap)+1):
            for v in range(max(0, need-u), min(y, cap-u)+1):
                price, bins = solve(x-u, y-v, slots-1)
                candidate = price+max(s*u-r*v, 0), ((u, v),)+bins
                if best is None or candidate < best:
                    best = candidate
        return best

    return solve(r, s, k)


def polynomial_sign(a, b, r, s):
    """Sign of the defining equation at y=a/b, cleared of denominators."""
    n = r+s
    left = n**n*(a*b)**(r*s)*(a**r+b**r)**r*(a**s+b**s)**s
    right = r**r*s**s*(b**n-a**n)**n
    return left-right


def bound(r, s, k, bits=60):
    exponent, bins = deviations(r, s, k)
    if bits < 1:
        raise ValueError("positive precision required")
    top = 1 << (bits+(r*s).bit_length()+4)
    lo, hi = 0, top
    while hi-lo > 1:
        a = (lo+hi)//2
        if polynomial_sign(a, top, r, s) < 0:
            lo = a
        else:
            hi = a
    if not lo:
        raise ArithmeticError("increase precision")
    return (Q(top, hi)**exponent, Q(top, lo)**exponent), bins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["r", "s", "k"]:
        parser.add_argument(arg, type=int)
    parser.add_argument("--bits", type=int, default=60)
    args = parser.parse_args()
    interval, bins = bound(args.r, args.s, args.k, args.bits)
    print("K bracket (rounded for display)", *(f"{float(x):.15g}" for x in interval))
    print("Root counts by thread", bins)


if __name__ == "__main__":
    main()
