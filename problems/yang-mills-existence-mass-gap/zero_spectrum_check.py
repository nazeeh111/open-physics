"""Scaling, temporal multipliers and center counting controls."""
from fractions import Fraction as Q
from itertools import product
from math import expm1, log, exp


def evaluate():
    modes = dilations = traces = sectors = inversions = 0
    for j, k in product(range(2, 26), range(1, 51)):
        h = 2**(-j)
        x = h*h*k*k/2
        a = -expm1(-x)/(h*h)
        assert 0 < a <= k*k/2+1e-10
        if h*k <= 1:
            assert k*k/4 <= a + 1e-12
        modes += 1
    for n, l, q in product(range(3, 19), range(1, 11), range(1, 11)):
        kinetic = Q(l, 2*n)
        potential = Q(q*n*n, 2*n**3)
        assert n*(kinetic+potential)==Q(l+q, 2)
        inversions += int(Q(q*n,2*n**3) != potential)
        dilations += 1
    for d, n, s in product((3, 8, 14), (3, 4, 6), (0.25, 1., 3.)):
        power = 9*d*n**3
        length = 4*(power+1)/(s*n)
        assert power*length - s*n*length**2/2 < 0
        for a in (2., 5., 11.):
            logcost = 3*d*(log(a+1)+log(1+(a+1)**2))
            assert logcost <= 9*d*log(1+a)+3*d*log(2)+1e-10
            traces += 1
    for n, z, j in product(range(3, 17), (1, 8, 27, 64), range(1, 24)):
        assert (j+z-1)//z == 1+(j-1)//z
        h = 0.001
        s = 0.15
        a = (j+z-1)//z
        ratio = exp(-(a-1)*h*h/n)
        assert abs(ratio**(s*n/(h*h))-exp(-s*(a-1))) < 2e-9
        sectors += 1
    print(modes, "multipliers,", dilations, "dilations,", inversions, "wrong normalizations,", traces, "trace losses,", sectors, "sectors")


if __name__ == "__main__":
    evaluate()
