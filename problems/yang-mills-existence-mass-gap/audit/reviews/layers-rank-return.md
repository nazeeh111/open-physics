# Independent review of neutral-layers, sections 3 and 4

I reviewed Stack+ packet a87f29807200d4ae0f3557263029a6c4699ad512291a4290337a0fbf19d85a46. Integrity and current match passed at review. The artifact digest was 19d9399e4c2a1671344a73f136e7ed479a38c6ca6d70699bc6fc3a015d3fb1ff. I take the simple invariant ground state and the uniform one-plane second moment of sections 1 and 2 as inputs to this review.

## Verdict

The energy, multiplicity and symmetry conclusions pass. In the final prose state that there are at least exp(cH) positive eigenvalues counted with multiplicity in (0,C/H]. The phrase “with multiplicity ≤ C/H” could otherwise read as a bound on an integer multiplicity. The plane swaps remain extra physical symmetries. Jointly projecting to their trivial representation would kill every proposed nonconstant product.

## Reconstruction

A distinct plane choice has a different character under the commuting plane swaps. Any symmetric difference furnishes a unitary commuting with the form and acting with opposite signs on the two products. This kills the norm and form cross terms before the later symmetry sums. Every product has a nontrivial character for k>0 and is orthogonal to the ground state. Each global exchange in one orientation acts with sign (-1)^k. Gauge actions, ordinary seams, loop center shifts, loop inversions and the allowed automorphisms preserve every f. In particular no commutation of each such transformation with every individual plane swap is needed. Permutations and reflections of coordinates act by relabeling with no phases because the extrema function uses the real adjoint character and is invariant under inversion. These conclusions concern the stated global operations, even if a modified interaction happens to acquire extra symmetries.

Multiplication by these bounded smooth products is admissible in the ground-state form identity, and only derivatives in the loop variables survive. Even intersecting planes of different orientations use disjoint loop variables. Each plane gradient squared costs at most C/H² since its H² pairs of bounded derivatives carry factors H⁻². Summing the diagonal costs over all choices gives (H−k+1) times the stated elementary-symmetric expression in each orientation, by counting the available extra plane. This does not require plane independence.

Write a=3/4−η and b=1/4−η. Markov's bound and a union bound put all three W's above 3H/4 with probability at least one half if J is large enough. Since every A lies in [0,1], the recursion for t e_t subtracts at most t−1 from the sum of all A's. Thus B ≥ (aH)^{3k}/(2(k!)³). The i-th contribution before the extra-plane factor is at most kB/(bH) on W_i≥H/4. On its complement the ratio of the pointwise upper bound to B is at most

\[
 \frac{8k}{H}\left(\frac{1}{4a^3}\right)^k .
\]

This is bounded by 8k/H because a³>1/4. A plane with e_k zero can have e_{k−1} positive, so this split is important. The total weighted energy estimate follows, and after Markov's inequality at least B/2 distinct positive-norm triples remain because the norms squared are at most one. Translation and cubic transformations preserve this good set.

A nontrivial purely translational stabilizer of one orientation contains a cyclic subgroup of order r≥2 dividing H and k. Its invariant subsets are unions of translation cycles. There are at most binomial(H/r,k/r) such subsets. The union estimate for bad triples is then at most 3H(eH/k)^{5k/2}. Stirling gives a lower bound for B relative to this loss with exponential base a³ sqrt(e/η)>1 at k/H→η. For k=2 there are exactly H/2 nonfree pairs out of binomial(H,2) in each orientation and the good norm follows directly from the expectation of the six defects. This gives a loss of order H⁵. At zero momentum even the nonfree triples could be retained.

On any free translation orbit, every momentum occurs once in the regular representation. Orthogonality of the individual character vectors keeps the Rayleigh estimate on the entire orbit span. For the joint cubic and zero-momentum count sum all orbit elements with equal positive coefficients, once per distinct image. The orbit size is at most 48H³. Orthogonality between orbits and the full form estimate permit min-max inside the invariant space. The excluded ground state remains orthogonal there. No claim about local overlaps in the original Wilson phase follows.

## Discriminating control

The standard-library script work/wilson-resume/layers_rank_check.py has SHA-256 22448f9b42cdf83f1a6ff92b5784e87fa43284a3c0715bafa5130ddc50eb18c0. Running python3 -B on it tested all one-axis stabilizers and enumerated free translation and full cubic orbit counts for (H,k)=(4,2),(8,2),(12,2),(8,4). These give 1, 10, 35 and 56 joint orbits respectively. Opposite pairs explicitly miss odd momentum. At H=256,512,1024 a total of 375 correlated two-atom laws, including e_k=0 with e_{k−1}>0, pass the weighted estimate. At H=16384,k=128 the analytic lower bound gives more than 2^128 orbits even replacing e by 3 in the upper bound. These finite arithmetic checks do not verify the spectral input from sections 1 and 2.
