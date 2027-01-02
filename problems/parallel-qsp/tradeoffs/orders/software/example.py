"""Rational enclosures and the six optimal costs in Figure 2."""
from fractions import Fraction as Q
from math import prod

from bernstein import U, isolate, require, run

def costs(d, q, m):
    """Enclose the known optimum by monotone interval evaluation."""
    b, roots = isolate(d, q, m)
    for p in range(1, d // 2 + 1):
        r = min(m, p)
        lower = Q(b + 1, U) ** (-p * q + r) * prod(
            Q(U - x - 1, x + 1) for x in roots[:r])
        upper = Q(b, U) ** (-p * q + r) * prod(
            Q(U - x, x) for x in roots[:r])
        require(lower <= upper and upper - lower < Q(1, 10**15))
        yield p, lower, upper

if __name__ == "__main__":
    print("d=12 q=3 m=4")
    print("p lower upper (millionths, outward)")
    for p, lower, upper in costs(12, 3, 4):
        a = lower * 10**6 // 1
        b = -((-upper * 10**6) // 1)
        require(a + 1 == b)
        print(p, a, b)
    print("Independent Bernstein check d q m assignments sets norms")
    run(12, 3, 4)
