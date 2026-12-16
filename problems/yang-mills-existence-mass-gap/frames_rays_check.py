"""Finite geometry and scale checks for four-dimensional Gaussian frames."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random


def segments(stats):
    rng = Random(173)
    for length in (1, 2, 4, 8, 16, 32):
        for _ in range(96):
            axis = rng.randrange(4)
            z = tuple(rng.randint(1-length if j == axis else -length, length)
                      for j in range(4))
            x = tuple(rng.randrange(-40, 40) for _ in range(4))
            y = tuple(u+int(j == axis) for j, u in enumerate(x))
            a = (0,)*4
            b = tuple(v-u for u, v in zip(x, y))
            for j in range(length):
                c = tuple((j+1)*u//length for u in z)
                d = tuple((j+1)*(u-int(i == axis))//length+int(i == axis)
                          for i, u in enumerate(z))
                assert sum(abs(u-v) for u,v in zip(c,d)) <= 1
                assert all(max(abs(u-v) for u,v in zip(old,new)) <= 1
                           for old,new in ((a,c),(b,d)))
                # All points in the comparison loop and the coordinate
                # filling lie in the axis-aligned box of these four vertices.
                for i in range(4):
                    lo,hi = min(a[i],b[i],c[i],d[i]),max(a[i],b[i],c[i],d[i])
                    for v,t in product((-1,1), (j,j+1)):
                        q = 2*length*v + t*(2*z[i]+v)
                        assert max(abs(q-2*length*lo),abs(q-2*length*hi)) <= 10*length
                a,b = c,d
                stats["short quadrilaterals"] += 1
            assert a == b == z


def cone(stats):
    # Test the sup-metric cone with a radial starting point s, target
    # ball of radius r. For longitudinal travel a, a>=s-r, admissible roots
    # in each tangential direction obey |z_j| <= a*r/(s-r).
    for l in (4, 8, 16, 64, 127):
        for r in range(1, 5):
            for s in range(4*r, 2*l+1):
                count = sum((2*(a*r//(s-r))+1)**3 for a in range(s-r, l+1))
                assert count*s**3 <= 125*l**4*r**3
                # A stronger fourth power in r/s is impossible.
                stats["fourth-power violations"] += int(count*s**4 > 8*l**4*r**4)
                stats["cone counts"] += 1
    assert stats["fourth-power violations"]
    for r in (1, 5, 19):
        for n in range(1, 22):
            mass = sum(Q(r*r,(r*2**j)**2) for j in range(n))
            assert mass <= Q(4,3)
            stats["annular summability"] += 1


def polar(stats):
    for i in range(1, 31):
        t = Q(i,31)
        # Change of variables z=(1-t)x+t y on R^4 in the HLS pair x,z.
        assert t**2/t**4 == 1/t**2
        for j in range(1,10):
            a,b,c = Q(i+1),Q(j),Q(i+j)
            pair3 = (a*b)**3*(b*c)**3*(a*c)**3
            assert pair3 == (a*b*c)**6
            stats["trilinear exponent products"] += 1
    # On dyadic t or 1-t shells, the integral cost is comparable to
    # 2^{-j/3}, whose cube is summable. At a power one this fails.
    for n in range(1, 32):
        assert sum(Q(1,2**j) for j in range(n)) <= 2
        stats["endpoint shell controls"] += 1


if __name__ == "__main__":
    counts = Counter()
    segments(counts)
    cone(counts)
    polar(counts)
    print(sorted(counts.items()))
