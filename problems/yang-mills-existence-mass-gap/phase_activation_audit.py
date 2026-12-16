"""Finite controls on the distinct-label activation and time-moment estimate."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, factorial, prod


def coefficient(g):
    r = g+1
    c = [1] + [0]*r
    for q in range(1,r+1):
        c = [sum(c[j-m*q]*comb(g+m-1,m) for m in range(j//q+1)) for j in range(r+1)]
    return c[-1]


def cyclelens(p):
    remain = set(range(len(p)))
    while remain:
        i = min(remain)
        k = 0
        while i in remain:
            remain.remove(i)
            i = p[i]
            k += 1
        yield k


def entropy(power, xs):
    return sum(x**power for x in xs)


def checks():
    sample = moments = time = strict = 0
    assert coefficient(2)==10 and coefficient(8)==164560
    for g in range(1,11):
        r = g+1
        R = coefficient(g)
        # l_g exceeds 24 log(3) R, so 24R suffices for this test.
        for n in range(24*R,24*R+40):
            s0 = 2*g*n
            m0 = s0//(R-1)
            assert s0 + m0*(R-1) <= 4*g*n
            assert R-1 <= Q(4*g*n-s0,m0) <= Q(8*g*n-s0,m0) <= 6*(R-1)
            sample += 1
    for g in range(1,5):
        r = g+1
        for n in range(r,r+3):
            for t in range(1,5):
                xs = [Q(i,n)**t for i in range(1,n+1)]
                direct = sum(prod(z) for z in permutations(xs,r))
                terms = [list(cyclelens(p)) for p in permutations(range(r))]
                form = sum((-1)**(r-len(cs))*prod(entropy(c,xs) for c in cs)
                           for cs in terms)
                assert direct == form and direct > 0
                assert factorial(r)*r**r*(2*g)**g >= factorial(r)*r*r**(r-1)*(2*g)**g
                moments += 1
    # Cauchy in an explicit rational-energy basis. Compression to a
    # single final spectral value would miss off-diagonal transitions.
    for w,lag in product(range(4),range(1,5)):
        for P in range(16,25):
            x = [Q(1),Q(2,3),Q(1,2)]
            B = [[1,1,0],[0,1,1],[1,0,1]]
            G = [[sum(B[l][i]*B[l][j] for l in range(3))
                  for j in range(3)] for i in range(3)]
            num = sum(B[l][i]**2*x[i]**(P-2*w-lag)*x[l]**lag
                      for l in range(3) for i in (1,2))
            m4 = sum(sum(G[i][j]**2 for j in range(3))*x[i]**(P-4*w)
                     for i in range(3))
            rest = sum(x[i]**(P-2*lag) for i in (1,2))
            assert num**2 <= m4*rest
            strict += int(num > sum(B[i][i]**2*x[i]**(P-2*w) for i in (1,2)))
            time += 1
    print(sample, "activation grids,", moments, "cycle sums,", time,
          "fourth-moment estimates,", strict, "off-diagonal controls")


if __name__ == "__main__":
    checks()
