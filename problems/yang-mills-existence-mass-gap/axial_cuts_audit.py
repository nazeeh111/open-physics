"""Exact oblique closure and rank-loss controls."""
from fractions import Fraction as Q
from itertools import product


def checks():
    geo = tensor = loss = 0
    for p,d,c,u in product(range(12,28),range(1,6),[Q(1,8),Q(1,6)],[-1,0,1]):
        delta = c*d
        w = p-2*delta
        t = Q(u*d,96)
        assert d-t > delta and p-d+t < p-delta
        for x in [Q(d),Q(p,2),Q(p-d)]:
            n, m = x+t, x-t
            V = (delta-t,delta-x)
            assert sum(V)==2*delta-n and V[0]-V[1]==m
            V2 = (delta+t,x-delta)
            H2 = (2*delta-x,-t)
            assert sum(V2)==n and V2[0]-V2[1]==2*delta-m
            assert sum(H2)==2*delta-n and H2[0]-H2[1]==2*delta-m
            assert d-delta <= V[1]+w <= w-(d-delta)
            assert d-delta <= V2[1] <= w-(d-delta)
            assert w+d <= H2[0]+2*w <= p+w-d
            assert abs(V[0]+w-V2[0]) >= w-2*abs(t)
            geo += 1
    # A sum of X maps of rank one need not be small on joint
    # contractions unless the number of slices is included.
    for n in range(2,13):
        # For swap S=sum Eij⊗Eji, multiplication maps S to n I
        # despite product norm 1. Exactly n diagonal contributions
        # per diagonal entry and zero elsewhere.
        count = [[sum(int(i==a and i==b) for i in range(n) for j in range(n))
                  for b in range(n)] for a in range(n)]
        assert count == [[n*int(a==b) for b in range(n)] for a in range(n)]
        tensor += 1
    # Check all losses in exponent with ρ chosen tiny vs b,κ.
    for b,p in product([Q(i,10) for i in range(1,17)],range(4,56,4)):
        rho = b/125
        kap = b/(8*p)
        assert -b/2 + rho/2 + 2*rho <= -b/3
        assert -b/3 + 2*rho <= -b/4
        assert -b/4 + kap*p/2 <= -b/8
        loss += 1
    print(geo, "oblique placements,", tensor, "swap countercontrols,", loss,
          "rank and cutoff comparisons")


if __name__ == "__main__":
    checks()
