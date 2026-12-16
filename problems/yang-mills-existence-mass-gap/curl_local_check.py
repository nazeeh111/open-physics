"""Exact scalar controls at the local projection and finite energy cap."""
from fractions import Fraction as Q

r = Q(1, 1024)
assert 52*4*r < Q(1,4)
for N in range(1, 17):
    n = N+2
    K = 4+2**(N+1)+4*3**N*(2*n/r)**n
    p = (4*K)**(-2)
    b = p/4
    assert (2*b*b)/(b*p)==Q(1,2)
    assert (1-Q(1,4))-Q(1,4) > 52*4*r
    for j in range(2, 66):
        # Compare per-band cost after N+2 time splittings.
        cost = 2*(j+1)**N*(2*n/(r*(j-1)))**n
        assert cost <= 2*3**N*(2*n/r)**n/(j-1)**2
    assert K-2 == 2+2**(N+1)+4*3**N*(2*n/r)**n

for m in range(4,81):
    a = Q(1,m)
    # For M(s)=s^5(1+s) on (0,1] a cap with N=5 need not force
    # every selected near-maximizer to tend to zero.
    scores5 = [(j*a)**5*(1+j*a)/j**5 for j in range(1,m+1)]
    scores6 = [x/j for j,x in enumerate(scores5,1)]
    assert max(scores5) == scores5[-1]
    assert max(scores6) == scores6[0]
    # The tail sum with k=6 has a fixed fraction of the s^5 scale.
    assert sum(Q(1,(j-1)**6) for j in range(m,2*m)) >= a**5/64
    # k=7 already gives an extra factor s at p=0.
    assert Q(1,6*(m-2)**6) <= 11*a**6

for n in range(6,23):
    for x in range(1,65):
        assert Q(1,(1+x)**(2*n)) >= Q(1,(2*x)**(2*n))
print("1024 band costs, 16 rare projections, 77 cap and tail controls, "
      "1088 positive-weight comparisons passed")
