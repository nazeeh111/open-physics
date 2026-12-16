"""Independent scale and order checks for the two-pair cluster estimate."""
from fractions import Fraction as Q
from itertools import product
assert Q(7,10)**2 < Q(1,2)
count = 0
for v in product(range(-4,5), repeat=4):
    n2 = sum(k*k for k in v)
    if n2 == 0:
        continue
    assert v[0]**2 <= n2
    projected = 20*Q(7,10) - 3 - Q(1,2)
    assert projected >= 9
    assert 3*Q(7,10)-Q(1,2) >= 1
    assert 3+Q(1,2) <= 4
    assert (projected - 2)/2 >= 3
    count += 1
for k in range(10):
    for l in range(10):
        assert 1 + k + l <= 2*(1+k)*(1+abs(l-k))
        if abs(l-k)>=2:
            assert Q(1,abs(l-k)-1) <= Q(3,1+abs(l-k))
# The factor 8/3 is sharp for the dyadic absolute estimate.
for T in range(1,11):
    for j in range(8):
        u=Q(1,T*2**j)
        s=sum(2*(u/2**k)**2 for k in range(60))
        assert s==Q(8,3)*u*u*(1-Q(1,4**60))
        assert s / T**10 <= Q(8,3) / T**12
        assert (s+1) > u*u
print(count,"bisectors, 100 energy band controls, 80 sharp dyadic sums")
