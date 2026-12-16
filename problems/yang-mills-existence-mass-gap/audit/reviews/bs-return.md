# Bounded purity independent review

12 December 2026 UTC. I used Stack+ review packet 2602ca555e68bb83e874acbd709e001f1cb632848bc91a9d34e89f11327f74fb. Its manifest and current files verified. I read the requirements, bounded-purity.tex and bounded_purity_check.py, and the corresponding claims in magnetic-purity.tex lines 78–104 and thermal-rank.tex lines 67–113. The external construction is an assumption for this review.

## Intended result and decision

A sufficiently small aspect ratio with inverse purity at most $g+1/4$ at one size bounds the transfer gap after $g$ levels on every sufficiently large rectangle, with multiplicities and arbitrary splitting below the bound. Matching applies to the same dense family on the same sequence. A Lorentz orbit excludes any finite list of positive subthreshold energies in the limit. One claimed short-time tail estimate in the intermediate theorem is false. The following repair preserves the physical argument.

## BS1. High severity, lines 98–104, 286–294 and 320–329

If $j=0$ the sides may all be $2n$, so $N_j=n$ exceeds $\max_i s_i/(2g)$ when $g>1$. Raising a sum to a power below one reverses the inequality required for the claimed tail.

An exact counterexample to the distinct-label theorem as stated takes $g=2$, $n=3$, $\theta=1/2$, $M=2^{432}$ and
\[
Z(t,s,u,v)=1+M\,2^{-tsuv}.
\]
The spectrum of $T_{s,u,v}$ is one and $M$ copies of $2^{-suv}$. All four directional assumptions hold. Here $2gn=12\ge R-1=9$, $C=8^3(2(3^{60}+1)6\cdot3^3\cdot4^2)^3<2^{332}$. For sides in $[6,24]$, the excited weight at time three is at most $2^{-216}$, so the probability of three distinct labels is at most $3\cdot2^{-432}<1/(2C)$. Yet on the side-six cube the post-$g$ tail at $k=2\ge6/4$ is $1-2^{-432}>2^{-1/3}=\exp(-\gamma k)$. I checked the constant and the cubed inequality by integer arithmetic.

Use $k\ge\max(n,\max_i s_i/(2g))$ consistently. In the physical application all parent sides eventually exceed $2gn$ because the auxiliary sizes are bounded in physical units. The criterion for cubes of side at least $4gn$ already has sufficient room. The example does not disprove the stronger single-purity premise.

## Remaining checks

- Lines 155–178. Conditional avoidance of fewer than $r$ labels bounds $D$ below by the $g$th power of the post-$g$ probability. The ordered-products argument yields the squared bound under doubling.
- Lines 185–278. Distinct interpolation nodes suffice because the repeated bases add their coefficients. The exponent $u\ge R-1$ handles a zero endpoint by the derivative bound. With transverse transfer the sample at side $qt$ controls the powered transverse tail at $s/t\ge g$, recovering one power of $\delta$. Replacing each power sum in the signed expression costs at most $B\delta$.
- Lines 302–318, 343–351. The $qt$ lengths remain admissible during each coordinate replacement. The finite list scales under doubling, with all new entries above its old upper endpoint covered by interpolation. The recurrence for $\delta_j$ and the post-$g$ eigenvalue ratio hold also at the starting index.
- Lines 382–438. The two comparisons imply $W(t,s')^{1-t/s}\le W(t,s)^{s'/s}$. Power doubling then returns the bound at $g+1/4$. The stated $P_g$ dominates the logarithms needed at time $n$.
- Lines 496–569. The square root estimate pairs $L-4w$ with $L-2t$ as required. Retaining the initial levels converging to zero gives nonnegative limiting low-energy atoms and a positive remainder controlled at every later fixed lag. After averaging, polynomial approximation transfers each vanishing continuous spectral test to the entire phase support. The common finite set of energy values cannot contain a positive-energy Lorentz orbit. Neither the large-time nor the Lorentz step interchanges cutoffs and volume.
- Lines 586–663. Bounded physical auxiliary sizes at fixed aspect and the ordered limit inferior support the claimed subsequence. The Wilson estimate itself remains open.

The supplied script passed 788 spectral cases, 56 extrapolations, 495 spatial tests, 13 signed-polynomial cases and the five listed constants. Its tests did not exercise the failing starting-index inequality above.
