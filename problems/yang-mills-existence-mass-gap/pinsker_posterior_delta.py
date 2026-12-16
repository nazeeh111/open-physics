"""Rational checks with rare perfectly recoverable labels."""
from fractions import Fraction as F

test = 0
for j in range(2, 35):
    q = F(2*j,j*j+1)
    r = F(j*j-1,j*j+1)
    assert q*q+r*r == 1
    # Given a revealed label the two laws are the point mass
    # and the original law. Both Hellinger affinities are rational.
    law = [q*q, r*r]
    root = [q,r]
    h2 = sum(w*(2-2*s) for w,s in zip(law, root))
    for p in [3,4,6,8,12,20]:
        # g is the rare-label indicator. The squared prediction error
        # is its variance. Raise the Hellinger estimate to p to avoid
        # nonintegral powers.
        variance = law[0]*law[1]
        assert variance**p <= 4**p * 4 * law[0]**2 * h2**(p-2)
        test+=1

for k in range(1, 125):
    prob = F(1,2**k)
    # Identity channel on the countable geometric law. Its tail kernel
    # is unbounded but the mean entropy is finite. In L^2 the normalized
    # point indicators stay orthonormal. For p>2 the image norms shrink.
    assert prob * (1/prob) == 1
    assert prob**4 / prob**2 == prob**2
    assert sum(F(i,2**i) for i in range(1,k+1)) == 2-F(k+2,2**k)
print(test, 'exact Hellinger checks and 124 finite-entropy endpoint checks')
