"""Exact chord, rounding, loss and layer-bracketing checks."""
from fractions import Fraction as Q
from math import factorial


def check():
    ntests = skew = bracket = 0
    for n in range(2, 258):
        assert (16*n)**(n-1) <= 2**(7*n)*factorial(n-1)
        for l in (100*n, 100*n+3, 103*n+9):
            nodes = [Q(3,4) + Q(i,16*(n-1)) for i in range(n)]
            grid = [Q(int(x*l+1) if 2*i<n else int(x*l),l) for i,x in enumerate(nodes)]
            assert grid[0] >= Q(3,4) and grid[-1] <= Q(13,16)
            assert all(y-x >= Q(1,32*n) for x,y in zip(grid,grid[1:]))
            assert all(3*(1-x) <= Q(3,4) for x in grid)
            ntests += 1
    for k in range(1,128):
        c = Q(1,2)
        a = c/k
        assert 2*c+2*a-c/24 == 47*c/24+2*a
        assert a+13*c/8+7*c/24 <= 47*c/24+2*a
        for j in range(4,13):
            ell = 48*k*j
            w = 32*j
            g = 16*j
            assert w % 2 == g % 2 == 0
            assert k*(w+g) == ell
            assert ell//k >= g >= ell//(j*k)
            bracket += 1
        for r in (Q(3,4),Q(25,32),Q(13,16)):
            t,x = r*a,a
            assert 2*c*t == 2*c*r*x and t*2*k==2*c*r and x*2*k==2*c
            assert 2*c*r+a <= 13*c/8+a
            skew += 1
    return ntests,skew,bracket


if __name__ == "__main__":
    print("rounding, axial, bracketing", *check())
