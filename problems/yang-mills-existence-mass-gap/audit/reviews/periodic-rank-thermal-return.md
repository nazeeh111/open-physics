# Periodic-rank review and a positive-shift replacement

I verified Stack+ 4b5ae7d02361a585855580018dff44a122017cd8b6e2478867c579eaae202052
with --current at the project root and read the periodic-rank.md snapshot at
SHA-256 077779b70d3427e263f96fbdd1ddc76d31095603c98b3d58f9368b11c10e22b1.
I also checked the common requirements and the support and rank arguments
in the two evidence files. This is a bounded mathematical review and a
new sufficient cooling criterion from the thermal specialist.

## Main result

The stated argument works with its original all-negative-shift hypothesis.
The following stronger replacement works even when every fixed negative
shift ratio diverges. It retains arbitrary bounded local marks of fixed
physical size and tests at each fixed positive integer multiple of τ.

Use P,h,N,L and Z as in the packet. Suppose for a single fixed T₀>0 that

    Z(L+T₀)/Z(L) → 1.

This is equivalent to convergence to zero in probability of the initial
Gibbs energy. Indeed the deficit is the expectation of 1−exp(−T₀E),
bounded away from zero on E≥ε and bounded above by one. In particular
no exponential tail bound on E is required. For any 0≤T≤C the deficit
at T is bounded by ceil(C/T₀) times the deficit at T₀, by scalar
subadditivity. This holds also for rounded regulator-dependent lengths.

## Proof of the path comparison

Fix an interval of l steps with 1≤2l<N, t=lh bounded. Denote by K_j
the kernel of P^j and by ζ(x) the square root of K_N(x,x)/Z(L).
This function has unit norm and is translation invariant and gauge
invariant. In the periodic law on the interval, replace the exterior
kernel K_(N−l)/Z(L) first by K_N/Z(L), then by ζ⊗ζ.

For any measurable interval mark of absolute value at most one let A
be its integrated interval operator. Its kernel satisfies |A|≤K_l
pointwise. The first replacement changes its unnormalized numerator by

    Tr((P^(N−l)−P^N) A).

Factor this trace using P^(N/2)(I−P^l) and P^((N−2l)/2) A. The
first Hilbert–Schmidt norm squared is

    Z(L)−2 Z(L+t)+Z(L+2t).

The second squared norm is Tr(A* P^(N−2l) A)≤Z(L). To see this,
expand at the integer power N−2l using the pointwise nonnegativity of
K_(N−2l) and dominate both copies of A by K_l. The fractional powers
enter only the Hilbert–Schmidt factorization. These estimates hold
uniformly in the interval mark, including the sign of the exterior
kernel error, so they bound the whole variation after normalization.

For the second replacement positivity as a quadratic form implies
K_N(x,y)/Z(L)≤ζ(x)ζ(y), by the Cauchy inequality for positive kernels.
The difference of interval measures is nonnegative. Its mass is at most
1−Z(L+t)/Z(L) by contraction on ζ. With δ=1−Z(L+t)/Z(L), the total
variation in the convention sup over marks of modulus at most one is
therefore at most

    sqrt((Z(L)−2Z(L+t)+Z(L+2t))/Z(L)) + δ ≤ sqrt(δ) + δ.

This tends to zero for l=2r+jn at each fixed j. The reference ζ is
independent of j. The identity uses the same transfer on the same
spatial period throughout, with no replacement of the matched phase.

## Fourier and spectral steps

The signed interval measure is invariant under simultaneous translations
of both marks. For a finite translation group average first the common
origin, then the separation with the normalized character. The result is
the integral of the product of the two normalized discrete transforms of
the marks, with opposite frequencies and the conjugation already in the
left mark. On each configuration, Cauchy and Parseval bound the sum of
absolute products over all characters by one. Integrating gives an ℓ¹
error bounded by the preceding variation, with only a fixed product
of sup norms for more general bounded marks. Pointwise bounds alone
would not justify summing over momenta.

On the periodic cube the spatial reflection bounds are automatic for
the bounded marks. The same shifted exponents and summation by parts
as in center-momentum apply at each fixed j. The periodic coefficients
themselves need not be Hausdorff moments since they describe transitions.
Positivity on nonnegative polynomials follows only for the limiting
profiles, by the matched measure and continuity off the coordinate
planes. The corresponding positive functional on polynomials is
bounded by the constant moment times the sup norm on [0,1], giving
the claimed continuous field of measures.

For each fixed finite list of target intervals, inner compact bumps
and a small negative polynomial offset give sign margins off the
target and uniformly positive limiting moments on a common smaller
box. The surrogate has genuine moments of P at the same exact grid
momentum because ζ is invariant. The ℓ¹ error discards o(L³) grid
points per finite polynomial, so a common momentum remains among
the order L³ in the smaller box. No assertion of convergence at every
grid point of that box follows for the surrogate. The word and the
eventual threshold may depend on the interval and the finite list.
The detection assumption must hold in the selected supported phase
of the same sequence. Additivity and the invariant-rank comparison
then give the conditional bound stated in the packet.

## Discriminating examples

The script work/thermal16/periodic_rank_check.py checks 108 rational
two-state bridge comparisons, the Fourier averaging and Parseval bound,
and a family separating the two cooling hypotheses. Take h=1/m, L=m,
N=m² and a stochastic transfer λ I+(1−λ)J with uniform projection J,
λ=m^(−m²), on 1+m^(m⁴−1) states. The excited weight at time L is
1/m. The positive-shift hypothesis holds for every fixed shift while
the negative unit-shift excited weight is m^(m³−1). Even the mean
Gibbs energy diverges. This finite-kernel example concerns the logical
strength of the hypothesis, not Wilson dynamics.

The positive-shift estimate is still a hypothesis on a calibrated
Wilson sequence. This argument does not prove it or the bounded
zero-momentum rank required for a positive physical threshold.
