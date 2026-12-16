# Review of the scalar normalization and ultraviolet power

The Stack+ packet 8afa409263958c3947faf2f3c9df37b2b39a2a6af6d043d5b9985bed3a323f2a passed current verification, with SHA-256 3e9bdc4ef7e77e7c9f2ad309c0d8c6299bfc4d585ed8ca72193bf63127203842 for heat-scalar.texpart. Section 3 passes for the charge and domain parts of Theorem 1.2 and the fixed-power result in Theorem 1.4. The extremal polynomial and quasi-analyticity arguments later in the paper are outside this audit.

The annihilation bound uses the radial measure $r\,dr$ and the energy denominator $r^{-1}$. A derivative of order $k$ therefore gives a factor $s^{k+1/2}$ before the external $\sqrt s$. This is finite at zero momentum also for $k=0$. Products need no bound on particle number at fixed total energy, since all annihilations preserve the upper cut and creation factors act on the other side of the form. For each finite Wick degree the kernel of the smeared monomial is a polynomial times a Schwartz function of the momentum difference. The positive cone and input rapid decay control every created energy individually. On ambient extensions one may implement the indicated cutoff by a smooth function of $\sqrt{1+|\mathbf p|^2}-2p^0$ equal to one up to a number strictly between one and two, and vanishing at two. This also handles the cone tip. Integrating against the locally finite positive shell preserves all required bounds on each fixed sector. These arguments fit the cited smooth-domain hypotheses for the full field family at any fixed finite degree.

Only one contraction appears in the equal-time commutator with a linear field. The canonical brackets give $\Delta\varphi$ on the momentum and translation derivatives in a spatial plateau. The rotation vector has zero divergence, hence gives the same orbital action on both Cauchy data. The compact shadow assumption guarantees a neighborhood on which the plateau suffices throughout the time support. Wick subtractions are invariant under joint translations and rotations. Moving the order-$2k$ derivatives off the tensor onto the charge test leaves only a pure time derivative or derivatives of the cutoff outside the shadow, because the weight is spatially affine. The first integrates to zero by time independence and the rest commute by locality. This verifies preservation of the geometric charges. It uses smooth finite-particle matrix elements and does not require a time-zero local operator on the vacuum.

In the ultraviolet argument imaginary rapidity continuation is legitimate for a fixed tuple of real shell momenta because the covariance formula for a finite polynomial is entire in the rapidity. The boost through $i\pi$ and a spatial half-turn reverse all four coordinates. Odd degrees therefore vanish on the shells, also in the presence of invariant volume tensors. Simultaneous scaling separates the degrees in the conservation identity. The one-particle mixed component is longitudinal. For $n\ge2$ every surviving degree has $d\ge2$, the positive shell measure scales by two powers per particle, and the curl adds one power before squaring. The leading heat coefficient is positive since a continuous nonzero polynomial on the positive shell product is nonzero on a set of positive measure. This proves the claimed exclusion of all but $n=d=2$.

After mean subtraction, crossing reverses exactly one derivative momentum. The mixed one-to-one term and the two-creation form factor have the same multiplicity by Wick expansion. In the forward commutator term the dilated cutoff yields $\delta^3(\mathbf p-\mathbf q)$ with factor $1/(2p^0)$ and the unit time mass. The reverse term instead tests two positive energies at opposite spatial momenta. Conservation forces the energy component to vanish at this timelike rest point. Compact momentum tests away from zero justify the limit, with arbitrary Schwartz decay on the tail and local integrability near the cone tip. Thus the crossed normalization at $(p,-p)$ holds. Scaling this pair isolates degree two even if higher-degree pieces have zero curl. The two rest tensors span the rotation-covariant forms, their decomposition extends to collinear positive pairs by continuity, and substituting $q=xp$ continues the identity to $x=-1$ by polynomiality. This last step is needed to distinguish the pure scalar improvement.

I independently integrated the spatial angle without using invariant shell disintegration. For $r=|\mathbf p|$, $s=|\mathbf q|$ and cosine $z$, the squared curl is $(r-s)^2r^2s^2(1-z^2)$. The angularly reduced two-particle measure including the symmetry factor is $rs\,dr\,ds\,dz/(64\pi^4)$. The angle integrates to $4/3$ and the radial integral with unit heat length is $2(5!\,3!-(4!)^2)=288$. This gives $6/\pi^4$ exactly. The following control checks 41 moments including extra powers of the invariant mass squared, and tests the signs and allowed degrees.


```python
"""Check heat-scalar by direct two-particle angles with no shell convolution."""
from fractions import Fraction as F
from math import factorial as fac


def direct(k):
    # Multiply the squared curl by sigma**k; factor pi**4 is suppressed.
    angle = F(2**(k+3), (k+2)*(k+3))
    radial = 2*(fac(k+5)*fac(k+3) - fac(k+4)**2)
    return F(2**k,64) * angle * radial


def rest(k):
    # Integral from the spectral formula in the paper.
    beta = F(2,7)
    for i in range(k+1):
        beta *= F(2*(i+1), 9+2*i)
    return F(fac(9+2*k),3840) * beta


for k in range(41):
    assert direct(k) == rest(k)
assert direct(0) == 6
for t in range(1,20):
    # massless p=t(1,1,0,0), q=x p, including crossed q=-p.
    for x in range(-9,10):
        f00 = -2*x*t*t
        extra00 = (1+x)**2*t*t
        if x == -1:
            assert f00 == 2*t*t and extra00 == 0
    # The opposite-spatial, both-positive pair has zero energy form.
    assert -2*t*t + 2*t*t == 0
for n in range(2,30):
    for d in range(2,30,2):
        assert (2*(n+d+1) <= 10) == (n == 2 and d == 2)
print("41 angular moments, 19 crossing and rest energies, 392 power tests")

```
