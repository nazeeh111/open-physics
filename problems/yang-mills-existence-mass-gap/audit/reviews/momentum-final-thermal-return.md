# Spatial transfer and local spectral occupancy

I verified Stack+ 474a33325c88f31bc508168d4d59964e5f94325a499c2f144098770fc670da0d
with --current in work/wilson-resume. I reviewed center-momentum.tex,
SHA-256 2c1a17471df78f092d1ce2afe510707f4caaa7392696f4efcdb7ea88d1d9134d,
sections 4 and 5 and the supporting assumptions in sections 1 and 2.
The rank inequality in section 3 was used as stated. This is a bounded
independent review by the thermal specialist.

I found no blocking defect in the two reviewed sections.

- With both slabs of width w, the free exponents h and h' sum to N−2w.
  The transfer need not be normalized, because both exponent comparisons
  preserve that sum. Matrix Cauchy pairs A₁ with A₁* at exponents (u,v)
  and A₂ with A₂* at (v,u). For each nonzero eigenvalue pair the
  interpolation is exponential in u and hence convex. Both signed
  reflected separations are needed because swapping these exponents
  can exchange the two endpoints. Time reflection, conjugation and
  transverse translations preserve the self-pairings in the cyclic law.
- The forward difference is exactly (x−y)^s x^h y^(h'−s).
  For x≥y>0 the ratio to the shifted monomial is
  (1−y/x)^s (y/x)^(l−s), and for x<y it is
  (1−x/y)^s (x/y)^l. Maximizing gives a constant times l^−s since
  l≥2s. Both shifted free exponents stay at least D under the stated
  lower bound on torus distance. One first sends the cyclic time length
  to infinity for bounded insertions at fixed regulators, then removes
  the bounded truncation with the actual endpoint self-pairings still
  on the right. No cutoff-uniform L² bound on the original words enters.
- For a tail block of size B the discrete product rule costs (a/B)^4
  pointwise, including across the centered seam because all cutoffs
  are smooth there. The fourth finite-difference multiplier costs at
  most C(δa)^−4 at compatible grid momenta on a fixed compact subset
  avoiding the three planes. The count of order (B/a)³, multiplied by
  a³, therefore leaves a summable Cδ/B. The final periodic block uses
  B comparable to L. Local convergence at every sequence of grid
  positions approaching a fixed point and continuity of C_j give
  uniform convergence on each compact spatial set by a subsequence
  contradiction. Together these arguments establish the asserted local
  uniform Fourier convergence. Mere distributional convergence would
  not suffice.
- The L³ factor in the measure at fixed momentum is correct since
  a³N³=L³. The extra power λ^n controls the total mass with j=1 and
  removes the kernel. Polynomial approximation on [0,1] and the
  locally uniform bound on that mass recover continuous energy tests.
  A limiting contribution at the endpoint zero of the compactified
  variable would be irrelevant for the strictly interior tests used.
- Lorentz invariance, the forward cone, the simple vacuum and additivity
  give the open timelike region of masses above 2m. For m=0 a sequence
  of timelike masses approaching zero gives a nonzero null point by
  boosting to a fixed nonzero momentum before passage to the limit.
  The open-set detection assumption and the measure identity yield
  a dense open witness set in each box, not a witness at every prescribed
  point. Finite intersections produce a common smaller box, with
  positivity uniform on its closure. The compact energy support and
  a n_a→τ turn that positivity into actual occupancy of the specified
  open intervals. The separate Baire argument uses rational endpoints
  and gives the claimed residual set. None of these steps evaluates a
  spectral density at zero momentum.
- The rank contradiction takes g>4m and 2m<b<g/2, giving a finite
  uniform bound at energy b in any grid momentum. There is room to
  fit arbitrarily many disjoint intervals below b above the two-particle
  threshold on a small box off all three planes. Occupancy forces the
  contradiction on a fixed subbox as L→∞. No finite-volume eigenvector
  convergence is required.

The physical application still needs the joint tests in the stated
phase and an actual finite bound on the count at zero spatial momentum.

## Follow-up on the coefficient and distinct mass count

I verified Stack+ d351dc437508003fb5280ead12109ad6aa999bdd6fe6f2035c99522bd1ff90a8
with --current in work/wilson-resume. The revised center-momentum.tex
had SHA-256 44bab1cd6a27488b4fa2f09f4e64adb66fe0cfa151b67c619f917087af96779e.
The two requested additions pass.

- In the cycle calculation the eigenvalues of Q on mode j are
  cos²(π j/(2l)). Translation by l has parity (−1)^j. The extra
  uniform projection restores one on j=0 and the identity perturbation
  ensures strict positivity of the remaining eigenvalues. The second
  factor has one eigenvalue one and K−1 equal to 1−η. For large l the
  j=0 products all exceed x. The j=±2 values equal x before the
  second factor and hence do not pass the strict energy count.
  The j=±1 products all exceed y since (y+η)(1−η)−y =
  η(1−η−y)>0. The j=±3 modes have a loss of order l^−2 and cannot
  cross the threshold. Thus the ratio of counts is two, the coefficient
  tends to two, and log y/log x tends to 1/4 as claimed.
- Any finite set of distinct nonnegative invariant masses strictly
  below b gives disjoint shell intervals inside (0,b) on a sufficiently
  small common box off the coordinate planes. The nonzero null shell is
  included when zero is an invariant mass. The proof of the occupancy
  theorem needs only intersection of each shell with every smaller
  nonempty box, which holds by Lorentz invariance alone. Every sufficiently
  late regulator therefore realizes all those intervals simultaneously.
  The rank estimate and convergence of its coefficient give the stated
  lower-limit bound. Infinite distinct masses arbitrarily near m then
  contradict any subsequence with kth zero-momentum energy above g>2m.
  This step requires the stated accumulation of distinct masses and
  does not follow merely from degeneracy on one shell.
