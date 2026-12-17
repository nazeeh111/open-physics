# Independent review of one-grid recovery

Stack+ packet 2884f1a84114bd60d12cdac404cffcfe60f1ff2f9f9094552f465ee90bdcaa12 verified with current work/channel14/one-grid.md at SHA-256 b24ff6555515c2f63b93086caebd36eaebd8a5c34740b709665b9ad3e9dee4c0. The asymmetric cut, truncation and propagation estimates pass for the stated folded cone and matching assumptions.

## Unequal-width reflection

Use common centering with integer radii r_l,r_k covering the two full supports. Let A=x/h−r_l−r_k and B=N−x/h−r_l−r_k. The spectral product has weights x₁^A x₂^B. For the first mark choose self-pair gaps (A,B+2(r_k−r_l)) and for the second (A,B+2(r_l−r_k)). Indeed

\[
 4r_l+A+B+2(r_k-r_l)=N=4r_k+A+B+2(r_l-r_k).
\]

The geometric mean gives the original weight exactly. Both reflected traces have the original period. Pathwise Cauchy after reflection bounds each trace by the periodic second moment. At the near endpoint both adjusted B values are positive eventually at fixed l,k. At the far endpoint adjust A instead. Retain a positive buffer against zero eigenvalues. Unmodified gaps would give periods N±2(r_l−r_k), potentially invalidating normalization. Increasing the fixed additive radius for rounding and the buffer preserves the slope s(l+k).

At bounded physical x on either tail, the far-end ratio branch becomes constant after extraction since differences are O(1/L) by maximizing t exp(−tL/2). Only the two endpoint estimates enter. Temporal shifts of the second mark are transverse and preserve ordinary second norms. All n,l,k are fixed when passing to the regulator limit, with common countable extraction and bounds afterward independent of n. Growing mark sup norms do not enter. Smooth compact spatial tests and discrete summation by parts up to the edge of the fine zone identify the finite-coordinate part of the complex Gram marginal on the tails. At sampled positions |md|>R_lk its Fourier coefficients give the full measured coefficient. Thus the escaped part has trigonometric density of degree at most floor(R_lk/d). The finite part has an entire contribution from the central interval and two Laplace contributions off the imaginary axis with denominators bounded below by |Re p|. This gives the claimed growth with R_lk and α. A possible atom at zero is irrelevant for nonzero aliases.

## Truncation

Keep the positive matrix of measures on the joint compactification before applying any multipliers. Positive time moments determine the pushforward away from exp(−dE)=0. No discontinuous prelimit indicator is required. In the extracted Hilbert space the series defining v converges since α>dΛ. Continuous filters strictly below the cap pass back by finite truncations.

With J=floor((j−1)/2)−b₀/d the last included b_l leaves j−2b_l/d≥1. The first omitted b_{J+1} equals T/2 for j even, T/2+d/2 for j odd. The high-energy part of w_T costs at most C exp(−TΛ/2) in norm and the low-energy omitted part at most C exp(−αT/(2d)). The retained terms vanish at infinite energy. Squaring and using orthogonality gives C exp(−TΛ). On a forbidden set z_T vanishes, so the positive mass of w_T there has this full exponent. The factor-two comparison in the opposite direction again avoids losing half the exponent.

## Strip propagation

For every narrower closed strip than α/s the exponential series from the asymmetric support radii converges absolutely even with the linear prefactor in R_lk. The constants are uniform in T. Fix one nonzero alias m and write D=2π/d−Λ. On both side intervals of distances [Λ,D] from its center the folded modulus is at least Λ. Use the periodic extension for the escaped density. Nonnegativity gives the integrated estimate and one-sided Taylor estimates of every fixed degree recover the exponent fraction n/(n+1), including the endpoints. Use n for the derivative order to distinguish it from the spatial slope s.

The sine rectangle of height B has real displacement at most Λ cosh B and imaginary displacement at most Λ sinh B. Choose these strictly below D and α/s respectively. The proposed barrier is harmonic, nonnegative, zero on the horizontal sides and at most one on vertical sides. Its minimum on the real target is sech(π²/(4B)). Logarithmic subharmonic comparison applies also at zeros. For α≥Ds and dΛ≤π/4 take B=arcosh(D/Λ) directly. The imaginary excursion is only sqrt(D²−Λ²)<D so equality α=Ds is safe. The sharper arctangent barrier in alias-root-return gives 1−(4/π)arcsin(Λ/D) in this case. Every finite nonzero alias stays at least Λ from the imaginary axis.

For E₀<cΛ choose a fixed order n with E₀<cΛ n/(n+1) and let T grow. Positive weight below E₀ would contradict the strictly faster decay. Then take countable unions over energies, aliases and coordinate directions. The uncovered parts of a cell outside the middle interval already have zero low-energy weight by folded support. No interchange of a divergent derivative order or alias count with the regulator limit is needed.

## Scope

For the optional weaker folded condition specify whether support lies inside |p_fold|<A, or the cone is known only on that slab. In the first case use side intervals beginning at A in place of Λ and the stated energy cutoff in the truncation. In the second, for mere exclusion of escaped coordinates reduce the energy cutoff to Λ′<min(A,Λ). The arc Λ′<|p_fold|<A is then forbidden. Smallness there propagates around the compact circle. First use a sine rectangle with both controlled sides inside this arc to obtain a small complex disk with exponential decay. Apply three-circles on concentric radii r,2r,4r with 4r less than the strip width and r within the initial disk, then shift the center by at most r. Each step costs a fixed factor in the exponent, and finitely many steps cover the circle.

In Section 5, equality at all sufficiently large sampled positions identifies the two Laplace tails by Hausdorff uniqueness in exp(−dt). A possible atom at infinite rate is invisible on the open tails. Hausdorff uniqueness in positive temporal moments then gives equality there for compact low-energy filters. The finite-coordinate difference has compact Fourier support, hence an entire density. For nonnegative low-energy filters an open missing interval for both measures follows from folded support. The difference vanishes and the residual folded total mass removes any escaped part. Excluding finite aliases at the full cap uses the comparison continuum law's unfolded cone below that cap. This stronger hypothesis is essential. No Wilson construction or concentration estimate is supplied by the analytic steps.
