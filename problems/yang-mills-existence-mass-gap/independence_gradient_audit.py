"""Exact controls for the two-cone column and curl shell summation."""
from fractions import Fraction as F
from itertools import product

if __name__ == "__main__":
    # The support of the commutator can include all three difference balls.
    for x in range(-20,21):
        possible = {a-b for a,b in product((0,x),repeat=2)}
        assert possible == {0,x,-x}
        if abs(x) > 8:
            assert sum(abs(z-c)<=4 for c in possible for z in range(-24,25)) == 27
    # h_m=1 at one shell, multiply by 4^-j for the geometric positive measure.
    for m in range(24):
        sigma = F(1,4**m)
        mass = F(1,4**m)
        for n in range(24):
            s2 = F(1,4**n)
            q2 = sigma*mass/s2 if sigma <= 4*s2 else 0
            assert F(m==n,4)*mass <= q2
            assert q2 == (F(4)**(n-m)*mass if m>=n-1 else 0)
            if s2/4 < sigma <= s2:
                assert 9*s2/4 - sigma >= 5*s2/4
    # Local finiteness with nonsummable square roots.
    for k in range(1,129):
        h = F(1,k+1)
        assert h*h < F(1,k)-F(1,k+1)
    # Dyadic scale exponents of the commutator proof in 1+3 dimensions.
    for n in range(1,65):
        assert sum(F(1,4**k) for k in range(n)) < F(4,3)
    print("41 support, 576 shell, 128 endpoint and 64 dyadic controls passed")
