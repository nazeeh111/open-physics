# Angular charge and compressed curl

The source SHA-256 is  e162e18fb518c5feecfbd5b48f4bed90cd8e6026dcbc261c94719d957ef1b8ae. Stack+ packet 663477d4b470d2b4c910c591a2b26f0d79ec98302a3202a9e8e84105d04a512c verified against the current root. Sections 1–3 pass under the stated Wightman, domain and charge assumptions. I checked the geometric normalization, time averaging, induction, low-energy exclusion, and the indicated source interface. The subsequent norm-to-vacuum and spectral measure estimates are separate steps.

## Local normalization

On the pinned construction 319ecd5274241200b27bb5b143a59133fd670ea6, EveryPhase/Tensor.lean defines the Minkowski slots by $-\zeta_a\zeta_b$ with $\zeta_0=-i$ and $\zeta_j=1$ spatially. Both momentum columns have exactly the same factor $+i$. The spatial action is the tensor column action. In EveryPhase/Killing.lean one can take the real matrix $V_{ji}=1$, $V_{ij}=-1$ and zero translation. EveryPhase/Frost.lean supplies multiplication by the components of the geometric vector $Vx$ in touch_at, and the product of the spatial and temporal tests in pincushion_at. There is no division by two in the charge. EveryPhase/Charge.lean uses the open-ball spacelike reservation and the derivation $i[Q,A]$. EveryPhase/Implement.lean gives the product rule through Generated and the Force structure. The tests of the proof are compact, real and of unit time mass when normalized, and the cutoff derivative is spacelike to the fixed tested word for a sufficiently small mollifier.

Ordinary integration by parts on the distribution $\partial_i J_j-\partial_j J_i$ against $-|\mathbf x|^2\chi/2$ gives the intended $x_iJ_j-x_jJ_i$ term and a derivative-of-cutoff term killed by the reservation. For the infinitesimal action on $\partial_i J_k$ one must differentiate the orbital multiplier, producing $V_{a i}\partial_a J_k$ in addition to the tensor term $V_{a k}\partial_i J_a$. The remaining orbital derivative transfers to a radial test and vanishes there. Antisymmetrization sends $D_{ik}$ to $D_{jk}$ for distinct $i,j,k$. The independent check at the end fails on six basis tests if the differentiated orbital multiplier is left out.

## Bounded energies and exclusion

The single-insertion bound in OS/Slabs.lean and EveryPhase/Pack.lean has the form $C r^{-Q}$ at length one with padding $r$. A slab of width $2r$ has room for an insertion at its middle by the weak inequalities in buffer. Taking $r=(1+b)^{-1}$ gives the claimed bounded-energy cost since multiplication by either inverse heat factor on the cut costs at most $e$. EveryPhase/Projection.lean supplies the diagonal agreement of the compressed heat action by bHeat_pair and polarization. EveryPhase/Surjective.lean identifies the ordered planted vectors and surjectivity. The manuscript correctly requires the identification of real-time matrix elements as an input to applying these bounds. A slab inequality alone is insufficient for that identification. In one bounded window the translation action is norm continuous on the compressed forms because the spectral cone bounds all generators. Smooth spectral cutoffs inside the open energy interval preserve joint Schwartz word vectors by common translation convolution. Density and inner products of smeared vectors suffice to insert the sharp intermediate bands.

For the time average, the variation norm of a differentiated uniform probability of radius $1/(2j^2)$ is $2j^2$. The convolution estimate and the inverse Sylvester operator give $4^{-\lfloor\sqrt{Rg/8}\rfloor}$, dominated by $4\exp(-2\sqrt{Rg}/5)$. The high-energy difference for band $j$ is at least $a(2^{-l-1}+j)$. The coefficient $36$ follows after squaring since $(4/25)2^{13}>36^2$. The spatial weight costs $128\pi R_l^5/5$ after the two ordered products cancel the half. With $R_l=2^{14}4^l/a$ and input scale $a^{10}$ this gives exactly the recurrence after dividing by $a^5$. Its numerical induction has strict slack.

Finally the Schwartz test supported in transfer frequencies strictly inside $(-(a-c),a-c)$ confines the image of $P_c$ to $P_a$. Bounded-energy projections against an exhausting family of exterior windows suffice to show the image vanishes. A smooth truncation at time $L/2$ differs by a Schwartz tail against the polynomially growing spatial moments and tends to unit mass. The compact local law therefore identifies the projected vacuum commutator. The right-hand vector is the derivative on a compact word applied to the invariant vacuum, so projection induces differentiable vectors with derivative zero. This forces trivial rotations throughout the cut by totality. Half-turns reverse translations and force zero spatial momentum there. A positive-energy joint spectral projection strictly inside $(0,a)$ could be boosted to nonzero spatial momenta without crossing $a$, contradicting covariance. This excludes positive continuous spectrum there as well as eigenvalues.

## Independent controls

The following standard-library code passed 54 curl checks, including six discriminating controls, and 2560 band tests. It is also saved at work/trace-resume/curl_charge_audit.py.


```python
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

```
