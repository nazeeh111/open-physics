# Compact average and transfer audit

I verified Stack+ packet **7829f3cacbcf76bdc3c471e392c8109b8a5a6fe71464f66a48ed228627db0246** at the project root. The pinned SHA-256 of the manuscript is **2104f407d6a5cdf4606836b652e6cd7f0bcf36868883164eeac89107d1a06e9a**. Sections 3 and 4.4 pass. I checked the surrounding row, selection and support arguments used there, taking the lattice inequality and earlier continuum charge criterion as inputs.

The time shift in the one-point slab has the correct orientation for the positive-time convention. On each compact subinterval of the slab, an inner heat factor of fixed positive size can be kept on both sides. The remaining cone multipliers give norm continuity including the spatial translations. Compressing both exterior legs commutes with all translations and with the unitary and heat averages, so inversions can be carried out on bounded joint spectra regardless of growth of the point form at zero padding.

For the profile, each spatial summand is a difference of two variables in $[0,d_k]$, hence has support in $[-d_k,d_k]$. Each coordinate is individually even by construction. The sum of these half-widths is $h/8$. Arbitrarily many distributional derivatives can be put on distinct bounded-variation convolution factors. These derivatives are finite signed measures, and two additional compact bounded factors convolve to a continuous function. The remaining tail is a probability on shrinking supports. This verifies the smooth compact density, unit mass, and dilation law used in the moving-test argument.

On a bounded-energy compression the temporal average has scalar multiplier $\sinh(dx)/(dx)$. The pole at $i\pi$ in the logistic integral is double, with residue $-iy e^{-\pi y}$. The shifted horizontal edge contributes the negative of the same integral times $e^{-2\pi y}$. The resulting inverse is a probability average of unitary conjugations. The approximation by finite spectral step functions is in operator norm, with dominated convergence for each fixed conjugated input. For a spatial summand the derivative of the translated form is $-i\,\mathrm{ad}_P$ applied to that form. Integration by parts gives the printed positive sign on the left. The geometric series on the right has positive weights of sum one. For opposite displacements the generator changes sign. The two-operator row argument bounds the norm of the remaining map on arbitrary operator blocks, since the two quadratic terms in $PAP$ cancel exactly. The cone inequality applies to the commuting joint measure. Boundedness of the multiplier on matrix entries alone would not give this conclusion.

Removing the six spatial factors per layer consumes $6\sum_k\tau_k=\theta h$ of heat on each side. The temporal inversion costs no extra heat. All the operations commute on each compressed space, and the tail supports converge to zero. The norm of the original smeared slab controls every compressed slab, so the strong exhaustion by spectral projections gives the full operator estimate. No uniform tail-control estimate in the compression energy is needed.

The fixed support margin leaves the profile in the cell interior at all sufficiently small meshes, including its fixed-radius microscopic stencil. In the two-row product every tested point of the first row lies strictly below the plane $x_2=h$, and its reflection is in the second row with the same independently even profile. The time-reflection sign on every other mixed insertion occurs twice. The exterior words are total by analyticity of their common spatial translates. Their norms in the reflected direction are uniformly bounded for each fixed pair as the row grows. The two rows stay separated from each other and successive temporal slabs are separated even at the extreme profile positions. Finite sums and then convergence on separated compact sets suffice for the integrals. Reflection positivity gives nonnegative log-convex row moments and permits transfer of the root bound from a full-support mixture to the designated character by a positive-measure neighborhood at one fixed row length. This uses the ordered fixed-arity limits. Finally the physical multiplier $(2h)^4$ matches the recovered point padding at $\theta=1$, giving the exponent and scale in the main theorem.

I verified the temporal inversion by seven numerical quadratures, tested both signs of the spatial inversion at three profile widths and five frequency differences, and checked the scalar heat-row bound. At a nonzero frequency with $p d=2\pi$ an unpadded spatial inversion would already increase the norm of a single off-diagonal entry, and the off-cone control violates the row estimate. These controls do not estimate the actual Wilson cell.

```python
"""Temporal and spatial deconvolution tests with independent formulas."""
from math import exp,cosh,pi,sinh
from cmath import exp as cexp


def simpson(f,a,b,n):
    step=(b-a)/n
    value=f(a)+f(b)
    for j in range(1,n):
        value+=(4 if j%2 else 2)*f(a+j*step)
    return value*step/3


def logistic(y):
    return simpson(lambda s:cexp(1j*y*s)/(4*cosh(s/2)**2),-42,42,4000)


for x in [-9,-1.5,-.2,0,.2,1.5,9]:
    L=sinh(x)/x if x else 1
    assert abs(L*logistic(x/pi)-1)<2e-10
print("Temporal inverse passes seven logistic quadratures.")


# Set tau=1 without loss of generality, with d=3/(4 theta).
for theta in [.16,1,6]:
    d=3/(4*theta)
    q=exp(-d)
    for p in [0,.1,-.5,1,2*pi/d]:
        M=simpson(lambda u:cexp(-(1+1j*p)*u)/(1-q),0,d,2000)
        for s in [-1,1]:
            ph=cexp(-1j*s*d*p)
            inv=(1-q)*sum((q*ph)**j for j in range(512))
            total=(M if s>0 else M.conjugate())*inv*(1+1j*s*p)
            assert abs(total-1)<1e-10
        # No heat means that undoing the spatial average costs norm
        # already on a single off-diagonal matrix unit.
        if p==2*pi/d:
            assert abs(M)<.95
print("Two orientations of the spatial inverse and an unpadded failure pass.")


for k in range(301):
    u=k/30
    assert exp(-2*u)*(1+2*u*u)<=1
# The cone condition is indispensable to this scalar row bound.
assert exp(-2*.01)*(1+2*2**2)>1
print("301 row-norm bounds and the off-cone control pass.")

```
