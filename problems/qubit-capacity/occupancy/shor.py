"""Finite checks of the odds estimate and shell transfer on the [[25,1,5]] Shor code."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from functools import reduce
from operator import xor
from math import comb, prod

if not __debug__:
    raise RuntimeError("Assertions are required for these checks.")

n = 25
r = 2

def code_counts():
    # Bit and phase error masks of a block of five physical qubits.
    # Z_i Z_(i+1) checks see the bit mask up to complementation.
    # Adjacent XXXXXX... checks see phase parities up to simultaneous inversion.
    b = Counter()
    for x in range(32):
        w = min(x.bit_count(), 5-x.bit_count())
        for z in range(32):
            e = z.bit_count() % 2
            b[((x|z).bit_count(), w, int(w==0 and not e), int(w==0 and e))] += 1
    a = Counter({(0,0,0,0):1})
    for _ in range(5):
        c = Counter()
        for (k,w,f,g),v in a.items():
            for (j,y,h,i),u in b.items():
                c[(k+j,w+y,f+h,g+i)] += v*u
        a = c
    counts = [Counter() for _ in range(n+1)]
    # A nonempty bit pattern can carry either phase parity with no additional weight.
    for (k,w,f,g),v in a.items():
        counts[k][w+min(f,g)] += v
    for k,row in enumerate(counts):
        assert sum(row.values()) == comb(n,k)*3**k
    assert sum(row[0] for row in counts)==2**26
    return counts

def evalnorm(d):
    return min(sum(prod(F(j,abs(i-j)) for j in S if i!=j) for i in S)
               for S in combinations(range(1,n+1),d+1))


def syndromes(row):
    """Compute the full syndrome in 20 bit checks and 4 phase checks."""
    # For each physical qubit compute the syndrome of X, Z, and Y.
    columns = []
    for i in range(n):
        g, j = divmod(i, 5)
        x = ((1 << (i-1)) if j else 0) | ((1 << i) if j < 4 else 0)
        # Check index in the preceding line used the site index,
        # skipping the last slot in each block. Keep phase slots disjoint.
        z = ((1 << (25+g-1)) if g else 0) | ((1 << (25+g)) if g < 4 else 0)
        columns.append([x, z, x ^ z])
    for sites in combinations(range(n), row):
        for labels in product(*(columns[i] for i in sites)):
            yield reduce(xor, labels, 0)

reachable = set().union(*(syndromes(w) for w in range(3)))
weight_three = Counter(syndromes(3))
assert len(reachable) == 1366
assert len(weight_three) == 18915
assert len(weight_three) > len(reachable)
den = sum(weight_three.values())
assert den == comb(25, 3)*27
def prob(shift):
    return F(sum(w for key, w in weight_three.items() if key ^ shift in reachable), den)
assert prob(0) == F(176, 621)
assert prob((1 << 27) | (1 << 28)) == F(194, 621)
print("Weight three gives", len(weight_three), "syndromes vs", len(reachable), "through weight two.")
counts = code_counts()
f = [F(row[0],sum(row.values())) for row in counts]
g = [F(sum(row[i] for i in range(r+1)),sum(row.values())) for row in counts]
for j in range(n+1):
    for k in range(n+1):
        if abs(j-k)<=r:
            assert g[j]>=f[k]
assert g[3]<f[0] # an extra shell would be false
print('All',4**n,'physical Pauli errors counted. g(3)=',g[3],'< f(0)=1')
L = evalnorm(r)
M = evalnorm(2*r)
A = (M+1)/(M-1)
print('L_2, L_4, A_4:', L,M,A)
assert L==2*F(n+1,n-1)**2-1

def mean(q,profile):
    return sum(comb(n,k)*q**k*(1-q)**(n-k)*v for k,v in enumerate(profile))

for q in (F(4873,20000), F(1,4), F(1,100), F(1,10000)):
    p = mean(q,f)
    p2 = mean(q,g)
    assert p2*(1-p)>=L*L*p*(1-p2)
    a = max(0,1-A*(1-p))
    print('q, occupancy, enlarged occupancy, extraction bound:',
          *(round(float(z), 10) for z in (q, p, p2, a)))
    if q == F(4873, 20000):
        assert F(165, 100000) < p < F(166, 100000)
        assert F(970, 10000) < p2 < F(971, 10000)
pstar = F(1, 4)
q = F(4873,20000)
assert 2*(pstar-q)==F(127,10000)
print('The exact syndrome counts, odds comparisons and shell controls passed.')
