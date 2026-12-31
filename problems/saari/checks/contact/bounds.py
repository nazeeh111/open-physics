"""Exact finite-contact arithmetic. No Lie-derivative system is solved here."""
from math import comb, prod
from sys import argv


def polar(n, m, a, delta, d):
    degrees = [max(n, d) + i*(delta-1) for i in range(n)]
    return a**m * sum(prod(degrees[:r]) * sum(
        comb(n+m, j)*(degrees[r-1]-1)**j for j in range(n-r+1))
        for r in range(1, n+1))


def bounds(bodies):
    if bodies < 3:
        raise ValueError("use the elementary two-body proof")
    n, m = 6*bodies-11, comb(bodies, 2)-1
    return [polar(n, m, *row)+2 for row in [(4, 7, 5), (2, 3*m+5, 3*m+5)]]


if __name__ == "__main__":
    for bodies in ([int(x) for x in argv[1:]] or [3,4,5,6,10,20,50]):
        values = bounds(bodies)
        best = min(values)
        name = "inverse" if values[0] == best else "length"
        print(f"{bodies} bodies, {name}, {best.bit_length()} bits,",
              best if best.bit_length() < 500 else "value omitted")
