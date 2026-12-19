# Independent checks of the physical shell estimates

I reviewed shell-profiles.tex at SHA-256
61a497760b4a3c1c3e92ce526689561adcfea8cc17df4932c7351a93ef39e0e5
on 19 December 2026 UTC. I found no blocking issue in Sections 5–9.
The kinematic argument does allow timelike spectrum tending to zero
with no massless pole.

## Matching and order of limits

The ordinary prediction estimates use a common selected history and
its forward conditional law at all fine levels. The marked input after
cutoff and volume removal is the identification of the range of W
with the embedded centered physical point fields. The proof of the
gapped alternative needs the entire range to belong to the vacuum
complement. Inclusion of B alone suffices for the one-component
gapless lower bound. Nine directions require inclusion of the momentum
densities and traceless spatial stress, including the Wick factors.
Spatial intertwining is used when introducing the Fourier cube in
Section 7. The stronger averaged bound also requires coordinate
symmetry on the joint laws and rotation and analyticity of physical
two-point functions. Agreement on the dense grid passes to the
rotated combinations by analytic uniqueness. No action of the cubic
group on W needs to be assumed in advance. The thermal and unselected
link spaces alone would not supply any such identification.

The assumption on the translation charges in Section 5 is separate
and decisive. It yields the weighted curl lower bound with uniform
constants on the full compact word domain from nested-effects,
Theorem 1.3. Taking \(a=u^{-1}\exp[-K(\log u)^{1/5}]\) before
removing the two spectral tails gives the pointwise lower bound
with \(o(1)\) in the exponent. The subsequent dyadic argument uses
the full weighted estimate again. It would be invalid to infer a
nonzero dyadic limsup from the pointwise exponent alone.

## A strengthening of the polarization inequality

Use the orthogonal spin-two projector in the rest frame. At squared
mass \(\sigma>0\) and \(r=|\mathbf p|/\sqrt\sigma\), the exact
coefficients per component after integrating the directions of
\(\mathbf p\), in the common shell measure, are
\[
 \frac23r^4,\qquad
 \frac{5r^2+2r^4}{9},\qquad
 1+\frac23r^2+\frac4{45}r^4
\]
for \(B,J,S\), respectively. The curl coefficient divided by energy
squared equals \(r^4/(1+r^2)\). Indeed the longitudinal boost
multiplies the two off-diagonal spatial components with one longitudinal
index by \(\sqrt{1+r^2}\) and the longitudinal diagonal by \(1+r^2\).
The full spatial Frobenius weight is then
\(5+10r^2/3+2r^4/3\). Subtract \(2r^4/9\) for its trace and divide
by five. The vector weight is the sum of \(r^2\) in the transverse
directions and \(2r^2(1+r^2)/3\) longitudinally. Scalar and null
parts can only increase the positive matrix.

The universal spectral comparison constant can therefore be increased
from \(1/5\) to \(2/3\), sharp in this class of polarization measures
by the energy-density ratio near rest. At any one momentum direction
the nine by nine restriction has rank five. Averaging directions before
applying the lower bound matters. Run python3 -ISB
shell_review_check.py for an independent rational
calculation from the four-dimensional covariant projector on seven
timelike shells, at fixed orientation and by exact fourth-degree
spherical cubature.

## Growing dimension

The tail comparison uses
\(\int_{(0,T^{-2}]}\sigma^{-2}\,d\rho_2\ge T^{-2-o(1)}\).
Over the cube of side \(2\pi/L\) the distinct translates are exactly
orthogonal in the unweighted integral. At
\(L=\lfloor T/(16k)\rfloor\) this leaves the stated exponential cost
in k. For \(k\asymp T^{\alpha/(1+\alpha)}\) the radius \(T/16\)
used for truncating the original inputs is essential. Truncation at a
power of \(\log T\) in that step would leave an error exceeding the
smallest direction. The width and radius errors both beat the minimum
Gram eigenvalue by taking the coefficient of k sufficiently small,
also for the endpoint \(\alpha=1\).

The loss in determinant controls interval counts through the
generalized eigenvalues at each pair of consecutive radii. It
does not identify a single subspace persisting on all intervals.
The test above also checks thirteen rational rank-one changes of
the Gram matrix whose surviving subspaces vary. Every step has
three unchanged directions, whereas after the full product all
four coordinate energies have decreased.
