# Coarse-time Wilson transfer and a stronger exponent

I verified the project-root Stack+ packet 5b6ce968d35c9a98bf69de7e1b3344974d1a086803d0d01576cfb4d4eb7b30d1 against work/channel14/short-wilson.md SHA-256 5559dde97dda3b8b5e6ca8a99b7a038096889cb635e38006b4927b89865e3e72. Section 4 passes under the pressure comparison in Sections 1–3 and the stated order of parameters. The altered action at momentum k needs Hk_i∈2πℤ, so for every indicated momentum simultaneously impose q|H. For R≥β^(1/16) the general pressure claim at nonzero tilt follows by simply using the untilted upper bound and γF≤C N/R⁴≤CN β^(−1/4), even though the winding error estimate was proved in the smaller-R regime.

## Original argument

The free update is by left multiplication of each link by an independent central Wilson increment. At a column with previous links a_1,…,a_R, the new product is the old product left-multiplied by the ordered increments conjugated by a_1⋯a_{j−1} at the corresponding position j. Conditioning on previous fields leaves the increments independent with the original laws. In a fixed real matrix coordinate, the centered increment after any such rotation and multiplication is conditionally subgaussian on the scale β^(−1/2), by the standard fixed-dimensional Wilson tail obtained from the normalizing Laplace estimate. The drift is O(1/β) from inversion symmetry and the second moment. The exponential supermartingale inequality up to Rn increments costs exp(−cβ/(Rn)) at a fixed positive displacement, uniformly in all initial states, once Rn/β is small. Each column uses disjoint increments. If F decreases by bM/2 between two times, at least a fixed fraction of columns must have changed their traces by a fixed amount, by bounded incidence and |φ|≤1. A union over column choices and a one-sided Schur estimate are sufficient, even when the opposite supremum is one. Since the cost of normalizing T^n is at most exp(C MRn), n=⌊a√β/R⌋ works with a small. The tilt branch uses endpoint half weights, giving the claimed logarithmic suppression cM√β/R⁴.

The gauge projector commutes with A, all F insertions and all tests of the short holonomies. Integrating the gauge at the last point gives the kernel for the projected power. Multiplying that kernel by a function of both projected endpoints commutes with the averaging in the last endpoint because the mark is separately invariant there. Torus time traces of the projected transfer are therefore exactly the periodic Wilson law. The skeleton spacing can have either parity, as time reflection uses the positive square root of the projected skeleton transfer. Spatial reflection acts directly on the original Wilson links with a conventional conjugated-side expansion. The R=1 repeated crossing variables act by conjugation, which is still a representation on the matrix space. The remaining bottom-slice argument of neutral-volume.md applies with H+1 layers, after the infinite cyclic-time limit at fixed H,R,β. If two successive near-center means lie in distinct disks, the average absolute displacement of the column traces is at least the center separation minus two radii, so a fixed fraction are marked. Chessboard and a binomial sum handle this event. The ground-state test constant on the disks has a one-step skeleton deficit bounded by that total exceptional probability times a fixed constant. Since all normalized eigenvalues belong to [0,1], the one-step deficit is at most the skeleton one. A central seam phase z_x=e^{ik·x} transports the character by translation on wavevector-compatible tori only, and changes the action.

## Improvement to logarithmic suppression cM√β/R²

Here is a new conjugation bound for the exact Wilson kernel. Work in the real ambient Hilbert space of the link matrices with the normalized trace inner product. Its dimension is D=6q²MR. Let L be F or any signed linear sum of the column traces of the form ∑_x Re(ξ_x φ_x) with |ξ_x|≤1. Along every ambient chord of two link arrays all matrices are contractions, and direct differentiation of the products gives
\[
 \|g\|^2=\|\nabla L\|^2\le CMR,\qquad
 \|\mathrm{Hess}\,L\|_{\rm op}\le CR .
\]
Each first derivative is bounded, and a row of the second derivative only meets a bounded number of columns, each with R terms.

For |s|R≤cβ choose b=β−K|s|R with K large enough and t=s/(2b). Write D_0=U−V. Taylor with the two endpoint gradients gives
\[
 s(L(U)-L(V))-\tfrac\beta2\|D_0\|^2
 \le -\tfrac b2\|D_0-t(g_U+g_V)\|^2+Cs^2 MR/\beta .
\]
Use the positive definite ambient Gaussian kernel at b with the two sets of arguments U−tg_U and V+tg_V. The unshifted Wilson factors on each side are just multiplication by an arbitrary nonnegative magnetic weight. Applying Cauchy in the Hilbert space of the Gaussian kernel bounds any bilinear form on nonnegative functions by the geometric mean of two self-pairings, respectively using minus and plus shifts on both arguments. For a same-sided shift the distance of the two shifted points is at least (1−C|s|R/β) times the original distance. Thus each self-pairing is bounded by the unshifted one at a=β−C'|s|R, with a≥β/2, using the original weights and normalization. Finally in positive semidefinite order on any subset of the ambient space,
\[
   e^{-a\|U-V\|^2/2}\preceq
       (\beta/a)^{D/2}e^{-\beta\|U-V\|^2/2}.
\]
This follows directly by comparing the two Fourier densities, and is valid after integrating against any finite signed measure. The use of pointwise order in the previous step was only on nonnegative functions. Hence for the normalized transfer
\[
   \|e^{sL}T e^{-sL}\|
       \le \exp(CM(Rs^2+R^2|s|)/\beta).
\]
This argument has no per-step extensive loss independent of s. It applies after projection since L is invariant.

Take s=√β/R² and n=⌊a_0√β R⌋. At powers j≤n the accumulated logarithmic cost is at most C a_0(1+R³/√β)Ms. For an endpoint test with F≥b_0M, either F≥b_0M/2 at all nodes or F<b_0M/2 at some j. On the former branch apply the pressure tilt, giving suppression exp(−cM n/R³). On the latter branch insert the two F thresholds at 0 and j and use the conjugated power, producing the extra term −s b_0M/2 in the logarithm. Choose a_0 small and sum over j. For a full matching of temporal changes select a phase ξ_x in {±1,±i} at each column so Re(ξ_x(φ_x(U)−φ_x(V)))≥δ/√2. The restricted kernel is dominated by exp(−sMδ/√2) times the corresponding conjugated kernel. The 4^M possible signs are absorbed since s grows at least as β^(3/8). All estimates hold on β≥C_*R^16. These changes improve the one-step mass exponent to cM√β/R² through the same contour argument, without changing the winding-sector interpretation.

Exact rational and quaternion controls in work/wilson-resume/short_orbit_check.py (SHA-256 9e76aca6b92bbf29da2202274c428c938dc9b86d19069a7a011141a19c00a0ea) pass 2,500 ambient-gradient comparisons, 4,096 two-link updates and 2,250 power schedules. They detect 188 failures on doubling the gradient shift and 1,536 failures from ignoring the conjugations.
