"""Exact certificates for the rational subharmonic extensions in the review."""
from math import comb, lcm
from fractions import Fraction as F


def energy(a, n, q, p, m, k):
    assert F(q, n) == (1+a)/2
    poly = {}
    def add(i, j, c):
        poly[i, j] = poly.get((i, j), 0)+c

    def term(i, j, c):
        s, h = F(i, n), F(j, m)
        g = -a+2*s
        # [ t^(2+a) Delta ] on t^(-a) lambda^s (1-w)^h
        add(i, j, c*(g*g-g + 4*h*g + 2*h*(2*h-1)))
        add(i+n, j, c*(-4*s*g-2*s-8*h*s))
        add(i+2*n, j, c*(4*s*s+4*s))
        add(i, j+m, c*(-4*h*g-4*h*h))
        add(i+n, j+m, c*8*h*s)

    term(0, 0, 1)
    term(0, k, -1)
    term(q, k, 1)
    if p is not None:
        term(p, k, 1)
        term(q+p, k, -1)
        term(p, k+m, -1)
        term(q+p, k+m, 1)
    return {ij: x for ij, x in poly.items() if x}


def bernstein(poly, lower):
    # x^k=sum_i binom(i,k)/binom(d,k) B_i^d(x).
    poly = poly.copy()
    poly[0, 0] -= lower
    n = max(i for i, j in poly)
    m = max(j for i, j in poly)
    data = {(i, j): v/(comb(n, i)*comb(m, j)) for (i, j), v in poly.items()}
    den = lcm(*(v.denominator for v in data.values()))
    weights = [(i, j, int(den*v)) for (i, j), v in data.items()]
    return [[sum(w*comb(s, i)*comb(t, j) for i, j, w in weights)
             for t in range(m+1)] for s in range(n+1)]


def midpoint(row):
    lft, rgt = [], []
    while row:
        lft.append(row[0] << (len(row)-1))
        rgt.append(row[-1] << (len(row)-1))
        row = [x+y for x, y in zip(row, row[1:])]
    return lft, rgt[::-1]


def certify(grid, depth=0):
    if min(map(min, grid)) > 0:
        return 1, depth
    if grid[0][0] < 0 or grid[0][-1] < 0 or grid[-1][0] < 0 or grid[-1][-1] < 0:
        raise ArithmeticError("violated at a corner")
    assert depth < 32
    halves = zip(*(midpoint(row) for row in grid))
    counts = [certify(tuple(zip(*g)), depth+1) for g in halves]
    return sum(c for c, d in counts), max(d for c, d in counts)


def test(a_den, n, q, p, m, k, lower):
    a = F(1, a_den)
    poly = energy(a, n, q, p, m, k)
    grid = bernstein(poly, lower)
    result = certify(grid)
    print(f"a=1/{a_den}, k={k}/{m}, extra exponent {p}/{n}, lower {lower}, "
          f"degrees {(len(grid)-1,len(grid[0])-1)}, patches, depth {result}")


if __name__ == "__main__":
    test(3, 3, 2, None, 3, 4, F(1, 20))
    test(6, 12, 7, 7, 1, 1, F(1, 100))
    test(8, 32, 18, 9, 5, 4, F(1, 200))
    old = energy(F(1, 6), 12, 7, None, 1, 1)
    x = F(49, 50)
    assert sum(v*x**i for (i, j), v in old.items()) < 0
    print("Original 1/6 expression rejects at (49/50,1).")
