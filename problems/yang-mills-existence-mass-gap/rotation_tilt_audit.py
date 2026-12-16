"""Projected gap controls for the submitted and strengthened rotations."""
from fractions import Fraction as F
from itertools import product


def original():
    count = 0
    r = 60
    for si, pi in product(range(-40,41),range(41)):
        if 30**2 <= si**2+pi**2 <= 40**2:
            u = int(abs(si) < 12)
            norm2 = 101+100*u
            for sig in product((-1,1), repeat=2):
                pts = sorted(2*r*k + d*6 + e*(sig[k]*si+u*pi)
                             for k,d,e in product(range(2),repeat=3))
                gap = min(b-a for a,b in zip(pts,pts[1:]))
                assert 25600*gap**2 > norm2*r*r
                count += 1
    print(count, "independent two-cell signs and projected-gap samples passed")


def split():
    gamma = F(2,5)
    p2 = F(67,100)**2 - gamma**2
    assert p2 > F(288,1000)
    for i in range(401):
        a = F(i,1000)
        c = 1-a
        for sig in product((-1,1), repeat=2):
            pts = sorted(2*k + d*c + sig[k]*a for k,d in
                         product(range(2), repeat=2))
            gap = min(b-x for x,b in zip(pts,pts[1:]))
            assert gap == c and gap**2 > gamma**2*(1+c*c/p2)
    assert F(1) > gamma**2*(1+1/p2)
    lam = F(6,5)
    tau = F(4)/(lam**2-lam**-2)
    assert lam**8*(1+tau**2) < 12**2
    assert F(4,3)*F(22,7)**2*F(68,100)**4 < 3
    assert 3*5**8*12 < 2**24
    print("1604 split-row samples and the refined threshold passed")


if __name__ == "__main__":
    original()
    split()
