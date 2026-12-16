"""Independent integer checks of the angular action and iteration."""
from itertools import permutations, product
from fractions import Fraction as Q

# For V sending e_i to e_j, the component rule is V[a,b]J_a, and
# orbital differentiation is V[a,b]x_b ∂_a. The curl must transform
# by only the full two-slot rule and the differentiated orbital term.
def spin(V, i, j, u):
    return sum(V[a][j]*u[i][a]+V[a][i]*u[a][j] for a in range(3))

count = 0
lost_orbital = 0
for i,j,k in permutations(range(3)):
    v = [[0]*3 for _ in range(3)]
    v[j][i] = 1
    v[i][j] = -1
    for a,b in product(range(3), repeat=2):
        u = [[0]*3 for _ in range(3)]
        u[a][b] = 1
        d = [[u[p][q]-u[q][p] for q in range(3)] for p in range(3)]
        w = spin(v,i,k,u)-spin(v,k,i,u)
        assert w == spin(v,i,k,d) == d[j][k]
        incomplete = sum(v[t][k]*u[i][t]-v[t][i]*u[k][t] for t in range(3))
        lost_orbital += w != incomplete
        count += 1
assert lost_orbital == 6

# Rational margins in the proof, independent of a and the energy spectrum.
assert Q(4,25)*2**13 > 36**2
assert Q(7,5)**2 < 2
assert Q(4*32,5)*Q(22,7) < 2**7
assert 8 < 29**2
assert Q(2**77*1025,2**93) < Q(32,2**10)
# log(2)<0.7 from three nonconstant terms of the exponential series
assert 1+Q(7,10)+Q(7,10)**2/2+Q(7,10)**3/6 > 2
for l in range(40):
    assert 2**l >= (1 + Q(2*l,5))**2
    for j in range(64):
        assert Q(4,25)*2**14*4**l*(Q(1,2**(l+1))+j) >= 36**2*2**l*(j+1)
        assert 16*(j+3) <= 49*(j+1)
print(count, "curl checks,",lost_orbital, "fail without orbital derivative, 2560 band checks")
