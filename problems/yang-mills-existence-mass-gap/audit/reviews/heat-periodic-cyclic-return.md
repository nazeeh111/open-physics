# Periodic products of paired predictions

Relative trace review of work/thermal16/physical-heat-periodic.md. I verified Stack+ packet 4dbff910fcff0ad1343862079c4715cde1c1eb76ae26be574c183314129b4c27 and compared it with the previous mixed-divergence argument and spatial-dirichlet.tex §6. Sections I–III pass under the stated hypotheses.

## Weighted residual and endpoint

Complete the sigma field of each pair by its entire exterior up to the two cuts. Separating the plaquettes makes the prediction unchanged. The resulting fields increase in j inside the cell. The multiplier Z_i is measurable even in the first of these exterior fields of cell i. The increments are therefore orthogonal in the norm weighted by Z_i and orthogonal to q_{i,0}. A residual of q_{i,j} against the stated predictor is half the previous increment minus half the next. Every predictor misses both differentiated slices. Cross terms within each pair have nonnegative sign in the sum-of-divergences estimate, since there is no adjacent-slice interaction within the pair. The fixed-temporal direct integral and the unconditioned Cauchy argument of the earlier note apply here.

The taper identity has endpoint coefficient (1−ρ)ρ^(n−1)+ρ^n=ρ^(n−1). After taking squared norms the weighted increment sum is bounded by the full squared norm including the initial term, hence by (√M+ρ^n B√E Z_i)². Shifting j to j+1 costs ρ^−2 and the omitted last increment costs at most B² E Z_i. This yields (2). In (1), for fixed k,t take the indicated limits with b₀ bounded away from zero. Then
    B √(E Z_i/M) ≤ B M^(−1/(2k)) +o(1) ≤ B/((1−ρ^n)b₀)+o(1).
There is no kth power of b₀ on the right. This is successive limiting control and need not be uniform in k or t before the inner limits.

## Fractional and rounded gaps

The insertion |A|² gives pointwise domination of the kernel, not positivity of U as an operator. Reversal gives the adjoint for that real insertion. Alternation with even k is needed for the exact Schatten norm at equal gaps. Trace Hölder against P^((k−1)N/k) gives the first inequality for equal gaps, since the trace of S times this power is Z E|A|². Deleting one cell replaces S by P^(N/k), whose k-norm is Z^(1/k).

At q=2,2k the indicated interpolation gives the one-sided estimate, with N−qw an integer at least N/2. In the integral of that whole trace there are q occurrences of V or its adjoint. The domination cost is B^(2q). Interpolation in 1/p is valid by the affine power N/p−w. Interpolate again between the left and right placements of the remaining real heat. Imaginary powers of P are contractions on positive spectral support. If needed first compress the interpolation to strict positive support and approach zero real gap from the interior.

Along the rounding path every actual gap differs from the equal one by less than one. For |z|≤N/(4k), for example, each real gap stays positive and each reciprocal exponent is between 3/(4k) and 5/(4k). This puts the exponents in [2,2k] for k≥4 and their reciprocals sum to one. Hölder therefore charges only the original Z and the appropriate powers of B. A Cauchy estimate on this disk gives the O_k(1/N) errors. At k=2 the given parity permits equal gaps exactly.

## Momentum and phase

In the tower step the exterior starting at W₀ contains the two complete reflection slices at 0,N/2. Conditioning the cell prediction again on these two gives the original reflection prediction. The bounded lift with a fixed exact smooth Fourier multiplier has sup norm bounded by its Wiener norm times the lift bound, including on the finite spatial subgroups. Reversal in time must be linear, as stated. Complex conjugation at the level of F would reverse the momentum of the alternating factors. Complex conjugation in the norm-squared kernel is consistent.

At fixed k and fixed t, the lower bound on the limiting reflection norm gives J≤C_Z exp(tE)/(1−exp(−tλ))+o(1). Thus the endpoint terms vanish upon growing t with E<λ. The factor in (2) divided by h² tends to k λ²/2 in this upper estimate. Jensen with the convex decreasing heat function gives the lower bound exp(−s k λ²). A uniform upper bound exp(−a) on a cofinal extraction forbids every E<√(a/(sk)) by first choosing an intermediate λ and then using the unbounded sequence of t.

The multiplier χ need not be even. Use the finite exact ball for the heat test and approximate |χ|² by trigonometric polynomials for the selected-phase averages. The same zero-displacement bound controls that error. The ball can be chosen inside the unwrapped grid since k is fixed. The condition dΛ<π excludes aliasing on the low-energy cone. Lorentz support then permits moving any nonzero spectral point of smaller invariant mass into the open ball around the desired momentum of magnitude p/k. This recovers the displayed square-mass margin. The argument selects k before all limits. It provides no estimate on the proposed Rayleigh quotient or on the phase comparisons themselves.
