# Bounded independent review of thermal curvature at geometric sizes

The pinned Stack+ review packet is 47a79eade39143f1ef6b16f06fbf54a221f78f7b00be1df9477ea41026b6adfc. I used stack+ review verify with --current and stack+ review show. Integrity was verified and the stale set was empty. I independently checked the five SHA-256 values against the manifest, then read requirements.md, curvature-descent.tex, its checker, the one-aspect and classification statements of shape-rigidity.tex, and the cutoff and physical passage in bounded-purity.tex. Line references below refer to the pinned artifact, SHA-256 b5be0d6fe1d0e36354907a26549b4ca58db8981fc789628e5e30a2079b1b9b66. I did not modify the source.

## Decision

The finite criterion, independence of the tolerance from the number of scales and the conditional matched-phase conclusion pass this review. The compact model gives the claimed obstruction. One argument should be added to justify convergence at each fixed outer period for the parent correlations. All estimates needed for this addition are already present. No strict Wilson estimate follows from the conditional criterion.

## CD1. Inner limit of the branch probability, medium severity

Lines 648–717 and 733–813 control the pushforward by a mixture with Gaussian weight depending on G. Lines 781–802 establish convergence of the conditional Gaussian characteristic functions at fixed j. At fixed j the other contribution M exp(−Δ L⁴) remains strictly positive, so the mixture weight involves the limit of G itself. The two inequalities at 524–529 suffice for the stated iterated limit superior on ratios and for convergence along suitable diagonals. They do not alone show convergence of the full inner sequence of parent correlations. For example an arbitrary bounded oscillation in G at a fixed j, however small compared with one at large j, would change a mixture of the point mass and a nonconstant Gaussian characteristic function.

Suggested addition after the walk estimates or before matching. At fixed j put D=mL>0 and u=k/P². On the parent δ=D/P. The multiplier at small p is 1−|p|²/16+O(|p|⁴). For k/P²→u>0, the Fourier bound at 553–555 and dominated convergence give

\[
 P^4\sum_v p_k(Pv)\longrightarrow
       \sum_{l\in\mathbb Z^4}\exp(-\pi^2u|l|^2/4),\qquad
 P^4p_k(0)\longrightarrow 16/(\pi^2u^2).
\]

Use the centered Fourier grid for the first limit and scale p by 1/P in the integral for the second. The Gaussian integral is (2π)⁻⁴ times the integral of exp(−u |z|²/16) on four-space. Also q^k→exp(−D²u/16). Thus log G tends to

\[
 \frac12\int_0^\infty \frac{\exp(-D^2u/16)}{u}
     \left(\sum_{l\in\mathbb Z^4}\exp(-\pi^2 u |l|^2/4)
                  -\frac{16}{\pi^2 u^2}\right)\,\mathrm du.
\]

The small-u Riemann sum is bounded by a constant times u⁻³ exp(−c/u) from lines 563–574. The large-u bound is C u⁻¹ exp(−c D²u) by lines 576–589. Both tails are uniformly negligible by the same dyadic decomposition or monotonicity near the respective endpoints. On compact u-intervals the two limits hold along every k/P²→u, giving the Riemann convergence. This establishes the fixed-j weight limit. The later step j→∞ now proceeds as written. No change to the theorem or to the model is needed.

## Sufficient conditions

* Lines 200–262. The leading spatial eigenvalue comparison uses arbitrarily large u on a fixed triple after the three transverse enlargements. The normalized leading term at (x,x,x,x) is at most one so that log W_N ≥ F(x,x,x,x), with the right sign even for negative bulk logarithms. The four successive lower extrapolations cost the sum S in the manuscript. At the stated ratio the strict slack in the denominator is equivalent to
  \[
       2(7+h)^4-8^4(1+h)=2(1-h)^2(h^2+30h+353)>0.
  \]
  Expanding the actual loss in powers of 1−1/x shows it decreases in h. The argument remains valid when the incoming h tends to one because h₀ is fixed.
* Lines 279–363. The pair identity includes no diagonal contribution. Retaining label 1 controls every label after k at time n−d with the common denominator bounded below by one. With W_n bounded, all first k limiting weights are zero or one, and the warm tail vanishes. The shape theorem applies at t=n−d≤(1−h₀)n even for n−d=2. Positivity and constant value along the base spatial triple force every volume exponent to vanish. The limit at moving x=N/n uses compact uniformity up to the sides equal to one, exactly as in the pinned shape theorem. The common integer rules out an arbitrarily small-curvature violation of the half-integer cutoff. This establishes a common one-step tolerance, with no deterioration as the list grows.
* Lines 366–376. Taking the size ratio still closer to one controls W_n directly by g+3/4. Then the probability outside g labels at time n is at most the unnormalized warm tail. Applying Cauchy–Schwarz to the first g labels gives the stated inverse purity bound.
* Lines 380–487. The required spatial lower side 4n₀ and lower heat time max(2n₀,max sᵢ/(2g)) agree with the repaired starting index in the companion proofs. On the matched parents P/n₀→∞ and the heat comparison applies at times at least L/2. The long-arc Cauchy–Schwarz factor has exponent L−2t. Removing the finite list of possible low positive energies by Lorentz orbits is valid after the phase-average, full-support and dense-probe conclusions. The finite threshold requires the nonzero vacuum complement as stated. I have not rebuilt or independently verified the external Yang–Mills construction.

## Compact model

* Lines 504–591. The factor 16, coefficient 1/2 of the zero-frequency tail and treatment of repeated links at side two are correct. Positivity follows by retaining only winding returns. The bounds require fixed aspect ratio only for the upper estimate. They are valid uniformly in the ranges of physical volume used for the model.
* Lines 595–642. The compact variables are ordinary circle variables with smooth cutoffs. On the scalar branch the change of variables has Jacobian 8R. The strictly positive coefficient in every Fourier mode of the last edge kernel makes its integral operator injective. Tensoring and the strictly positive slice multipliers preserve injectivity. Pointwise positivity gives simplicity. The logarithmic bound concerns the supremum of the action, without derivative bounds.
* Lines 645–717. The Gaussian cutoff removes at most 2V a¹² of its mass. The scalar density at the outer endpoint is bounded below by an a⁴⁸ factor times a fixed positive multiple of R, sufficient for the added a⁶⁴ term. Relative to the whole Gaussian the determinant compression has the correct direction by Jensen on the compressed eigenvectors. Restoring each removed edge costs at most 1+2/δ² in determinant. With the square root this leaves order a⁵ per deletion at fixed m, while there are only order a⁻⁴ edges. The common lower measure is adequate for bounded tests in total variation.
* Lines 721–844. The power margin 1−(1+h)/σ−α is positive, and 1−(1−h)r⁴/σ is negative. The upper part of the list has m r^{j+1}→∞ since M_j≤j. The compact positive-size conclusion for I_n/M_j also requires the rectangular time 2n, whose physical volume remains bounded. The parent smearing a³Σ f φ has the correct canonical normalization. The omitted zero mode is of order M_j^{2α}/L_j⁴ and vanishes in the outer limit. The reflected characteristic vectors span Fock space by the real-parameter derivatives and complex span argument given. The bounded exponential probes do not require uniform integrability of the raw scalar coordinate.

## Independent finite tests

The supplied script passed 432 dispersion, 1,053 size, 360 transfer, 170 compression, eight walk and 1,863 crossover cases. Independent controls are in work/topbootstrap/curv_independent.py. The exact portion checks 99 tangent slacks, six changing-volume examples, 28 determinant comparisons for one and two spatial layers of a 2×2×2×3 torus at masses squared 4^(−j), and twelve bounds on summed deletion and cutoff errors. The two-layer Dirichlet time eigenvalues are 1,3, the cut ones 0,2, and the periodic ones 0,3,3. These tests use a different shape and fractional masses.

For the fixed-j issue I separately computed folded and unfolded returns by distributing the k updates over four coordinates, then using one-dimensional binomial transition probabilities. At u=1 the sum of absolute errors against the two limits above for P=4,8,16,24 was approximately 0.56829, 0.09791, 0.02289, 0.01005. The twelve numerical cases include u=1/2 and u=2. This is a normalization check, with convergence justified analytically above.

## Optional sharpening for the exact input list

Theorem 1.1 never tests curvature at the largest size. To obstruct precisely that input list the same construction works for every r>(1+h)^{1/4}, by putting the crossing between 2j−1 and 2j. Take 1+h<σ<r⁴, 0<α<1−(1+h)/σ and replace r^{4j} in Δ by r^{4(2j−1)}. Every sampled curvature before the top is then in the first range, while the parent and its doubled time are Gaussian-dominated. The stronger version in Theorem 1.2 also tests the parent curvature and keeps its stated threshold. An exact two-color control at r=11/10 and h=3/10 in the independent script distinguishes a small curvature before the top from a large one at the top. This sharpening is optional and does not repair any failure of the existing bounds.
