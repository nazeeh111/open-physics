# Center action and pressure review

The thermal specialist checked Stack+ packet
c333971c234521af66cf261a8b3a4adc9092ce6fedefb860cb4e514daef70847
at work/wilson-resume. It verified with --current and the inspected
center-root.tex had SHA-256
f3f4c2e2d820de1450df8c069d91c4ae554b649a12351143a2b667cac5a96ed0.
I checked the model definitions and sections 3 through 5 against
holonomy-pressure.tex Theorem 1.1 and the stated asymptotic range.

I found one small qualification for the polar argument and no obstruction
to the asymptotic estimates in the reviewed sections.

- The linear product lemma has R≤β. The argument 1−ρ≤C/β directly gives
  uniform control of ρ^(−|I|) when β is sufficiently large. Say so there,
  or prove positivity of ρ on the remaining compact interval. The former
  suffices in the entire asymptotic range. For the latter one can use the
  expectation of the nuclear norm of tI plus isotropic Gaussian noise.
  It is even and convex, with strictly increasing derivative between any
  two distinct positive t because a positive-probability open set of
  perturbations has different unique polar maximizers at the two t.
  The derivative is the expected trace of the polar factor.
- The torus lift construction handles singular orbits by first variation
  at the initial orbit and conjugating its normal direction within the
  centralizer. In the interpolated limit, enlarging to adjacent nodes
  retains the absolute-continuity bound. Cauchy with W=2 sum u² gives
  4π divided by √c. Coroot reduction preserves the lift class, lowers
  the squared norm and cannot increase the Weyl-invariant convex count.
  A shortest lift gives equality on its radial path. The product lower
  bound and sequential upper bound respect the common quotient. I
  checked the classical counts and the exceptional diagram arithmetic
  in the text, without an independent enumeration of the exceptional roots.
- The pressure input matches the normalized real trace metric and allows
  compact connected semisimple groups. The transfer normalization cancels
  by subtracting the lower unweighted estimate. R⁴ eβ(R)=o(1) indeed costs
  o(M/R³) per step. The unused margin in t=1−κ is valid eventually.
- In the conjugation argument the independent Gaussian polar products
  need not belong to G. Orthogonality suffices for bounded differences.
  The Jensen cross pairing has the desired sign because the two tilted
  means are opposite. The self-pairings cancel those means. Completing
  the square with α'/(2β) gives α'²|g|²/(4β) at each endpoint. The
  quadratic Taylor remainder from a binary tree has no repeated loss
  because endpoint factors are orthogonal. With α=−s, undoing the
  conjugation subtracts the positive center price. A fixed gap in the
  tilted potential absorbs the interior errors for arbitrarily long paths.
- For a fully marked vertex layer, either the potential stays large or
  the conjugation estimate controls the first large drop. For a spatial
  matching, βM/R dominates the normalization cost O(MR). The temporal
  matching pays at most |Z|^M for the initial assignment. This is
  negligible on the scale Ms. Bond reflections use positive kernels as
  forms in time and tensor-product gauge projections in space. The
  normalization by the number of cells and the Hilbert--Schmidt trace
  estimate at fixed regulators survive the cyclic limit.

This review makes no inference on the physical gap. It did not assess
the proofs in sections 2 or 6 onward.
