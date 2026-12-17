# P12 · Yang–Mills existence and mass gap

> **Status for citation (2026-12-16, conditional comparison theorem, paper/ward-gap.pdf).** Under explicit Euclidean slab, spectrum and translation Ward hypotheses, including a unique vacuum, this unrefereed preprint proves the conditional comparison 0 ≤ m ≤ M ≤ 2m < ∞. Here m is the full vacuum gap and M is the lower edge of the energy-density spectral measure, so a gap in the energy-density channel would give a full vacuum gap of at least half its size. The assumptions are satisfied by a free massive scalar, which attains M = 2m, so the factor 2 is sharp. We have moderate confidence in the theorem. Lean 4 checks supporting lemmas only: the two endpoints of the argument, while the field-theoretic middle is paper-only. The preprint does not prove that any interacting four-dimensional theory, including Yang–Mills, satisfies the hypotheses. Whether the lower edge is strictly positive remains open.
>
> Pinned commit: [`7b1196e`](https://github.com/nazeeh111/open-physics/tree/7b1196e005ca0e0e2be8f9eecfc1a80f99d78b27/problems/yang-mills-existence-mass-gap) · Paper: [ward-gap.pdf](paper/ward-gap.pdf) (blob `d9a48c5`) · [Lean scope](lean/README.md) · [Independent checks](review.md) · [How to cite](#cite)
>
> Scope: this statement covers only [paper/ward-gap.pdf](paper/ward-gap.pdf). The other manuscripts in this folder have not been independently reviewed.

Concurrent work: Liuning Peng's public research note of 12 December 2026 (https://gist.github.com/Magicalliuning/f82c6c8e697f44584fb7d79e40320b01) proves the closely related comparison Δ ≤ M₁₂ = M₀₁ ≤ 2Δ, with M₀₀ = M₀₁ = M₁₂ for a conserved stress tensor and the same free-scalar sharpness, in a real-time Wightman setting with local momentum charges; this preprint, posted publicly on 11 December 2026 (commit 6dcffbb), works from Euclidean slab and translation Ward hypotheses; neither of these two notes cites the other.

**Open, checked December 12, 2026 UTC.** Clay asks for a nontrivial four-dimensional continuum theory and a finite positive physical mass threshold for every compact simple gauge group. The results here test specific routes from lattice models. [Clay status](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) · [Jaffe and Witten, §§3–4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf).

## From the energy density to the full vacuum gap

Let $m$ denote the full positive-energy threshold and $M$ the edge seen by the centered energy density. In a single nontrivial continuum phase with the stated Euclidean slab bounds, spectrum condition and translation Ward law, the [comparison theorem](paper/ward-gap.pdf) gives

$$
0 \le m \le M \le 2m < \infty .
$$

The local translation identity applies to **every field word**. Its integral over a surface halfway between two words can be bounded by continuing the stress insertion in a perpendicular direction. This transfers the energy-density estimate to a dense physical family. A free massive scalar attains the factor two.

For the assessed October construction the leading trace law supplies a finite-energy excitation in the designated phase. The remaining dynamical question is whether $M>0$. Two equivalent formulations are a strict energy improvement above the light cone for the energy density on an open momentum annulus and the vanishing absolute matrix defect in (4.2) on a fixed physical time interval. The second requires unbounded matrix size. For each finite size, a gapless example with a genuine translation generator passes all tests through that size. The theorem does not let a finite fit or an arbitrary single correlator certify a gap.

[LaTeX](paper/ward-gap.tex) · [Standalone arXiv source](paper/arxiv/ward-gap.tar.gz) · [Exact checks](ward_gap_check.py) · [Lean scope](lean/README.md) · [Independent checks](review.md)

## Selecting a phase and testing the thermal trace

*Status: not independently reviewed.*

A marker confined to an arbitrarily small fixed positive-time box can approximate a prescribed character phase on any finite list of separated tests. At a character of probability zero, normalized preparations approximating all its correlations converge weakly to zero. One cannot keep their entire complexity bounded. In a solvable comparison the optimal ratio of polynomial degree to observation time is $1/4$, compared with $1/2$ for a single power. [Article](paper/marker-cost.pdf) · [TeX](paper/marker-cost.tex) · [Source package](paper/arxiv/marker-cost.tar.gz)

For a rectangular torus write $Z(L)$ for the heat trace at temporal length $L$, holding spatial volume, mesh and couplings fixed. If $Z(L-h)Z(L+h)/Z(L)^2-1$ decays at rate $m>0$ along the common extraction for a fixed physical shift $h$, an upward-transition bound excludes $(0,m)$ for a dense matched family with subexponential fourth moments. A shifted temporal seam gives a second test. Those exponential estimates are open. [Article](paper/thermal-curvature.pdf) · [TeX](paper/thermal-curvature.tex) · [Source package](paper/arxiv/thermal-curvature.tar.gz)

## A Wilson model with area bounds and no neutral gap

*Status: not independently reviewed.*

In a spatially inhomogeneous SU(2) Wilson model at fixed spacing, every temporal rectangle has two-sided exponential area bounds. In the same vacuum the ground is simple and positive neutral energies accumulate at zero. The temporal coupling is fixed, and the spatial couplings are strictly positive with a finite upper bound and infimum zero. The construction uses open tubes and a summable perturbation. It separates a static-source test from the neutral mass question and leaves the homogeneous trajectory open. [Article](paper/neutral-spectrum.pdf) · [TeX](paper/neutral-spectrum.tex) · [Source package](paper/arxiv/neutral-spectrum.tar.gz)

## An interacting continuous-time gap at fixed spatial spacing

*Status: author claim, not independently reviewed.*

For Wilson theory on three spatial lattice directions, a block of temporal steps mixes a single group link. A two-copy expansion bounds the probability that spatial plaquette interactions transmit dependence across those blocks. The resulting lower bound concerns the physical transfer operator and is uniform in spatial volume. It applies to every fixed compact connected simple gauge group with a faithful unitary action, for sufficiently small product of the spatial and temporal inverse couplings. Strong-coupling gaps and weak-interaction stability are established results. This paper gives a direct finite-step bound, constants, and its continuous-time limit. [Paper](paper/slab-transfer.pdf) · [LaTeX](paper/slab-transfer.tex)

For SU(2), write the temporal coupling as b₀/aₜ and the spatial coupling as haₜ. If 0 < b₀h ≤ 1/8192, the continuous-time, infinite-spatial-volume construction has a physical spectral threshold between 1/(6b₀) and 16/b₀. A plaquette has nonzero finite-energy spectral weight, and its mean differs from its independent-Haar value for h > 0. The spatial mesh is retained. A separate square-tube example makes the temporal gap tend to zero with two increasing spatial couplings, even at fixed positive temporal couplings. The isotropic four-dimensional continuum problem remains open. [One-plaquette spectral certificates](slab_test/) · [Lean scope](lean/README.md)

On the weak-coupling side, an exact exchange of raw link values between two independent Wilson configurations forces the four edges of each fixed face into one component with probability tending to one. For SU(2) the maximal mean acceptance of a single raw-link exchange is asymptotic to 16/(3π³ᐟ²)(6β)⁻³ᐟ², uniformly over all periodic sides L ≥ 3. Exchanging the SU(2) links relative to their own staple directions instead gives expected rejection O((1+log β)/β). A common local tree gives a volume-uniform positive acceptance bound for more general compact groups when L⁴ ≥ log β. At any fixed finite volume, even repeated high-acceptance aligned exchanges retain a polynomial relaxation tail for a fixed center-neutral winding observable. The new proof covers all the compact simple groups considered here. It does not bound the physical energy of a contractible continuum probe. [Proof](paper/slab-transfer.pdf) · [Quadrature](slab_test/raw_swap.py)

## The selected phase from periodic Wilson correlations

*Status: not independently reviewed.*

The reflected correlation of a local word minus its translate by a fixed physical time τ is the second difference C(t) − 2C(t+τ) + C(t+2τ). It is nonnegative on a periodic Wilson lattice. In the continuum its energy measure is the original measure times (1−exp(−τE))². This cancels the vacuum and retains the support at every positive energy.

For a countable determining family, take the first j difference correlators and sum them with geometric weights, normalizing each by one plus its value at a fixed separated anchor. Exponential decay of this single sum at one growing **physical** separation per regulator would supply a full Hamiltonian gap. Log-convexity interpolates back to fixed separations before taking the continuum large-time limit. An adaptive converse holds for a diagonal of regulators approximating the same gapped hierarchy. Polynomials in the specified phase observables can be realized by inserting local words with long Euclidean time buffers. This gives an exact, non-effective rate formula for the designated phase, even when that phase has zero probability in the periodic mixture. The rate may be zero. The exponential Wilson bound remains unproved. [Manuscript](paper/phase-threshold.pdf) · [LaTeX](paper/phase-threshold.tex) · [Lean scope](lean/README.md)

Twelve new Wilson chains measured physical time-slice correlations. At β=2.4 on the periodic 6⁴ lattice the measured normalized second difference using lags 1, 2 and 3 was 0.10037 ± 0.00668. This finite-box check uses a one-step displacement and one smeared spatial plaquette probe. [Data and analysis](sweep_test/physical/)

## A full-spectrum test in one momentum band

*Status: not independently reviewed.*

For a bosonic relativistic vacuum theory of the stated kind, let m be the full positive-energy threshold. In any open spatial momentum annulus with inner radius p₋>0, the energy infimum among states invariant under the 24 proper cubic rotations equals √(p₋²+m²). A common lower bound c>p₋ in one such sector would therefore prove a full gap of at least √(c²−p₋²). Cubic averages of **all local field words** enter this test. The 24 translated averages of any one word retain its energy support in the continuum, with no uniform lower bound on their spectral weights. A periodic finite-volume rest state can evade these detectors. [Paper PDF](paper/cubic-gap.pdf) · [LaTeX source](paper/cubic-gap.tex)

An exact forbidden spectral region for matched words in the mixed continuum hierarchy passes to every character phase, including the designated phase, by full support and continuity of nonnegative filtered expectations. Thus the phase can have zero individual probability. Approximate mixed estimates need extra quantitative control before this argument applies. The missing estimate is a common **strict** improvement over the light-cone energy on that band for a dense physical family.

The paper gives a sufficient estimate for a symmetry-averaged Wilson update, with explicit requirements on the relation between its cutoff limits and the constructed theory. A Gaussian computation shows how many soft excitations can share nonzero momentum. At fixed p>0 the continuum trace estimate gives o(t⁻² exp(−pt)); that still permits an exponential rate of exactly p. [Gaussian calculation](momentum-control.md) · [Numerical implementation](momentum_check.py) · [Exact finite Vandermonde check](cubic_check.py) · [Formal scope](lean/README.md)

### Wilson update order and the physical gap

When a scan updates even-time spatial links, then temporal links, then odd-time spatial links, a sequence of j forward–reverse pairs can carry dependence by at most 2j+1 lattice time steps. This gives a sufficient rate of artanh(√γ)/a for decay in physical time, where γ is the auxiliary sampler gap in the momentum band. The paper also gives a version that allows slow sampler modes if their spectral weight vanishes on the physical probes. An explicit comparison couples a free massive scalar field to independent graph-valued variables. The sampler has arbitrarily slow modes on the selected momentum band, while those graph variables leave every finite physical energy window and all scalar probes avoid the slow modes. The scalar continuum theory has its usual mass m. The corresponding overlap estimate on the interacting four-dimensional Wilson trajectory remains open.

A snapshot after the even-time updates gives a bound in the opposite direction. Predictability of the even spatial slices from the odd ones puts an upper bound on the sampler gap. The paper derives this bound from the conditional law of the middle slice given its neighbors and tests it on a three-state chain with exact rational arithmetic. The finite-torus SU(2) experiments compare local loops, smeared loops and time-parity observables. They estimate lower bounds on the sampler's spectral radius. [Reproduce the experiments](sweep_test/) · [Formal scope](lean/README.md) · [Updated paper](paper/cubic-gap.pdf)

## Invariant mass in the continuum stress trace

*Status: not independently reviewed.*

Taking the assessed October construction’s positive-metric Wightman realization and its separated stress-trace asymptotic as inputs, the trace spectral measure has cumulative weight asymptotic to dim(𝔤) S³/(48π² log² S), with S denoting squared invariant mass in the stated convention. Thus this same selected phase has actual timelike spectral weight in every sufficiently high fixed-ratio window. At low mass, stress conservation and positivity exclude a massless trace pole and force integrability of s⁻² against the trace measure near zero. After removing a possible zero-four-momentum constant, the separated trace correlation is o(r⁻⁶) at infinity. A positive continuous spectrum can still accumulate at zero. [Paper](paper/trace-spectrum.pdf) · [LaTeX](paper/trace-spectrum.tex)

The paper constructs gapped and gapless conserved-tensor comparisons with matching ultraviolet coefficient and static response. They test the scalar deduction and do not furnish Wilson gauge theories. Run `python3 trace_spectrum_check.py` to check the normalization and tower formulas. The all-order radial moment criterion isolates an infrared estimate that is still missing even in this channel. [Finite-energy and spectral checks](lean/README.md) · [Conditional full-space criterion using reflected boxes](reflected-boxes.md)

## Weak-coupling action variance and the full white-noise limit

*Status: not independently reviewed.*

The total Wilson defect S on a periodic SU(2) four-torus has normalized variance h = β² Var(S)/V with joint weak-coupling, large-volume limit inferior at least **9/2**. For fixed p>1 and V≥p log B, h tends to 9/2 in normalized logarithmic probability on [B,Bᵖ] as B increases. Polynomial functions of the covariant Wilson Hessian define the local currents proving the lower bound. An integrated partition-function estimate supplies the upper comparison. [Ward paper](paper/ward-action.pdf) · [Standalone LaTeX](paper/ward-action.tex)

On dyadic unit-torus sequences with h→9/2 and log β≤V, the **full** centered width-two block action with normalization β/L² converges in law to white noise of intensity 9/2. The complementary scalar obtained by the earlier noise subtraction therefore also tends to white noise, of intensity 69/16. In this limiting scalar algebra the reflection Hilbert space consists of the vacuum alone. These particular observables, units and coupling sequences do not furnish a finite-energy Yang–Mills excitation. The outcome along a prescribed physical trajectory, at a different normalization and for other observables remains open.

Run `python3 ward_trace_check.py` to reproduce the flat-Hessian Fourier check and `tectonic ward-action.tex` in the paper directory to build the manuscript. The numerical trace test evaluates the finite-volume flat symbol; the interacting estimates use the analytic proof.

## Positive-time correlation test · December 3

*Status: not independently reviewed.*

On the same finite-volume coupling sets as the block-variance theorem, the normalized connected correlation between linear action measurements on two layers is at most C/(n+1) at cyclic separation n≥1. This estimate is uniform over both spatial weight profiles. It follows from site reflection positivity, discrete convexity in time and the uniform susceptibility bound. The separated covariance is identical after the conditional noise removal at block width two. A periodic Gaussian example attains this algebraic order under the same covariance constraints. The paper also gives positive spectral measures with the same susceptibility and any prescribed finite order of matching Taylor data but different lower spectral edges. This shows why these inputs alone cannot establish a physical mass threshold. [Positive-time argument and spectral diagnostic](paper/sweep-spectrum.pdf) · [Exact rational control](spectral_control.py)

## SU(2) action fluctuations on a refining four-torus

On dyadic tori of side L with L⁴ ≥ log B, a common set of couplings of measure at least B/2 in [B,2B] gives volume-independent upper and lower variance estimates for **every linear smearing of the blocked space-time action**. The lower estimate still holds after conditioning on randomly translated spatial wall histories. The proof combines reflection positivity, the derivative of the mean total action with respect to β, and independent conditional SU(2) link fluctuations. The coupling set depends on the volume and interval. The result does not identify the physical renormalization trajectory. [Paper PDF](paper/sweep-spectrum.pdf) · [Standalone LaTeX](paper/sweep-spectrum.tex) · [Single plaquette](su2-plaquette.md) · [Extensive time bins](bin-action.md)

On a unit torus with blocks of width two, condition on all links except the temporal links at sites with three odd spatial coordinates. For the centered action normalized by β/L², the conditional fluctuation converges to Gaussian white noise with covariance (3/16)∫fg. This noise limit holds throughout the stated large-volume weak-coupling range. On good coupling sequences the conditional means and full fields are also tight as random distributions. In every joint subsequential limit the white noise is independent of the conditional mean. Replacing each of several disjoint linear insertions by its conditional mean preserves their joint expectation exactly before passing to the limit. The limiting positive-time reflection space of the exponential cylinders is isometric to that of the remaining scalar field. Its positive-time spectrum, nontriviality after reconstruction, and relationship to the full Yang–Mills observable algebra remain open.

A separate sufficient mass-gap criterion uses Chebyshev filtering of local heat-bath updates. A volume-uniform sweep gap of order at least a² in the centered gauge-invariant sector gives a positive physical transfer threshold under the stated state-matching and reconstruction hypotheses. A slow sector can be retained as an explicit overlap error. On a two-dimensional SO(3) heat-kernel torus a topological observable makes the full sampling gap exponentially small in the inverse face time even though the physical circle gap is positive. [SO(3) control](so3-flux.md) · [Gaussian calibration](gaussian-sweep.md) · [Local-susceptibility bound](local-susceptibility.md) · [Abelian flux calculation](flux-control.md)

Run `python3 bin_check.py`, `python3 pivot_moments.py`, `python3 sweep_check.py`, `python3 flux_control_check.py` and `python3 local_susceptibility_check.py` for the supporting checks. Build the new paper with `tectonic sweep-spectrum.tex` from the paper directory. The white-noise theorem and Wilson estimates have analytic proofs. Lean verifies finite conditional-product cancellation and polynomial identities used by the spectral criterion.

## Physical-time blocks and isotropic thin graphs

*Status: not independently reviewed.*

The follow-up paper proves that the conditional joint density of transports on a coarse graph approaches product Haar measure. It gives an explicit consequence for reconstruction. On dyadic refinements with temporal and spatial spacing a and Wilson coupling b satisfying a(1+b)→0, bounded cylinder functions of fixed dyadic coordinate graphs strictly in positive time have a rank-one limiting reflection inner product. Their centered states have zero norm. Reconstructing the nontrivial theory requires additional observables such as renormalized local fields. [Paper PDF](paper/thin-graph-laws.pdf) · [Standalone LaTeX](paper/thin-graph-laws.tex)

A positive mechanism would bound the physical-time transfer on a dense family. At a fixed time separation τ, suppose distinct cells become independent once their wall histories are fixed, conditional correlations within cells have norm at most q<1, and observing the walls leaves at least a fraction δ>0 of every physical slice observable’s variance. Then the transfer norm on centered states is at most 1−δ(1−q). The paper also reduces both inputs to a single weighted two-replica variance inequality, permitting the conditional contraction to depend on the observed walls. The Gaussian calculation gives upper and lower bounds of order μR on the optimal residual fraction for small mass μ times physical cell size R. The bulk low-energy mode can survive even when correlations inside each conditioned cell decay rapidly. For Wilson fields the general lower bound proved here deteriorates as exp(−36bL³). The open-time Wilson cell norm at j steps is bounded above by (1−exp(−12b(ℓ+1)³))^j for cells of ℓ fine steps on a side. Both estimates degenerate when the mesh shrinks at fixed physical cell size. If the estimates can be transferred to an already constructed nontrivial theory, existence of a finite-energy vector then follows from the spectral projections of its self-adjoint Hamiltonian: their union over bounded energy intervals is dense. Proving the uniform lower threshold for that same theory remains open. [Derivation and hypotheses](wall-variance.md)

An independent SU(2) calculation gives a weak-coupling transfer ratio of (3−√8)² on one spatial square with all plaquette couplings equal. This number yields a diverging physical excitation energy when the time step vanishes. [Tube and strip derivations](tube.md)

Run `python3 check_paths.py`, `python3 wall_check.py`, and `python3 tube_check.py` for the graph, Gaussian and SU(2) checks. All three use the Python standard library. The paper builds with `tectonic thin-graph-laws.tex` from the paper directory.

## What the lattice comparison establishes

*Status: not independently reviewed.*

A partial gauge transformation at one corner of a loop gives a uniform bound on its holonomy law in terms of Haar measure when mixed plaquette couplings are bounded. The two paired couplings may grow arbitrarily. On an isotropic periodic Wilson lattice the elementary plaquette law instead concentrates at the identity at weak bare coupling. The total variation distance between these laws tends to one. This comparison even allows the anisotropic loop to be a growing simple mixed rectangle. It concerns bare loop variables. Renormalized observables could have different limiting behavior. For a fixed compact connected Lie group and faithful finite-dimensional unitary representation, separation holds even for mixed couplings bounded by b=o(β) when the isotropic reference volume is at least c log β sites. On every periodic side length at least three, b=o(β/(1+log β)) suffices. For k mixed corners separated by graph distance at least three, the distance of the loop law to Haar is bounded above by (1−exp(−32b))^k. The paper uses normalized Wilson defects. [Paper PDF](paper/mixed-loop-laws.pdf) · [LaTeX source](paper/mixed-loop-laws.tex).

This record makes no claim of a first proof in the literature.

## A cell construction that passes the classical test

Can a periodic arrangement of solvable plane models overcome the mismatch between the six bare quadratic coefficients? The answer to the classical cell test is yes. For axes numbered 1 through 4, give each oriented coordinate pair (i,j), i<j, its own family of sheets of period three. For each transverse k fix the coordinate modulo three to the rank (starting at zero) of (i,j) in the lexicographic list of pairs omitting k. Give plaquettes in those sheets weight B>0 and all others weight zero.

**Proposition.** The periodic Maxwell cell energy per site for constant prescribed curvature F is (B/9) times the sum of the six squared components of F, in the convention with no factor of one half. At the same time, in the finite rectangular free-box Wilson model at these couplings, all selected elementary plaquette traces are independent.

**Proof.** In each orientation nine of the 81 cell basepoints make one complete coordinate two-torus. For every periodic real edge cochain u the sum of its discrete curl over that sheet vanishes by cancellation of opposite boundaries. Expanding the squares of F+du therefore adds a sum of nonnegative squares to the energy at u=0. This proves the exact minimum including its normalization.

Two orientations with one shared direction have differing residues in the unique coordinate outside their union. Complementary orientations have no common edge direction. Parallel sheets are disjoint. Thus no link integral is shared between distinct sheets, even if two sheets meet at a vertex. In a free box each sheet is a rectangle. In one rectangle fix the tree comprising all horizontal links and the vertical links on the left boundary. Successive Haar changes of variables along tree edges set their holonomies to the identity in gauge-invariant integrals. Along each row of remaining vertical links the plaquettes are successive group increments starting at the identity. The triangular transformation from the links to these increments preserves product Haar by translation invariance. The Wilson density then multiplies by a separate class function of each plaquette. This proves independence of the traces; links outside sheets integrate to one. The box partition function is the single-plaquette partition function raised to the number of selected faces. ∎

The cell computation uses periodic *abelian linearized* curvatures. The probability assertion uses free boundaries and a compact gauge group. Periodic quantum sheets have global constraints. The vanishing coefficients leave uncontrolled modes, so the cell minimum supplies neither continuum compactness nor interacting quantum correlations. In particular, increasing B does not create a connected correlation between distinct selected plaquette traces in a free box. A candidate extension would have to couple the sheets and prove what survives at finite physical separation.

## From lattice decay to physical time

*Status: not independently reviewed.*

Shen proves uniform exponential decay of the connected elementary plaquette correlations in lattice distance for SU(N), allowing arbitrary finite paired inverse couplings and requiring small mixed ones. The four-dimensional bound has a decay exponent independent of those couplings. [Shen, Theorem 1.2](https://arxiv.org/pdf/2611.39042).

Here is a consequence in any positive transfer representation of such a time-translation invariant limit. Take a centered finite linear combination v of spatial plaquette traces on one time slice. With the transfer operator T normalized to have norm one, the stated estimate and the triangle inequality give

    0 ≤ ⟨v,T^k v⟩ ≤ C_v exp(−mk)

for all nonnegative integers k, with fixed dimensionless m>0. The positive spectral measure of v on [0,1] gives zero mass to (exp(−m),1]. Indeed any mass above exp(−m)+ε contradicts the estimate as k tends to infinity. As a result the autocorrelation at k₂≥k₁ is at most exp(−m(k₂−k₁)) times the autocorrelation at k₁. The prefactor cancels. Even if v depends on the cutoff, a finite autocorrelation at a fixed positive physical time along the sequence (bounded there uniformly in the cutoff) forces zero limiting autocorrelation at each later time as the temporal mesh tends to zero. This rules out finite-energy propagation through that family of probes. Extension to a full reconstructed theory requires the appropriate observables and density.

## A test for the remaining continuum estimate

Suppose the *same* reconstructed theory has nonnegative self-adjoint Hamiltonian H with vacuum vector Ω. Choose physical time τ>0 and write S=exp(−τH) on the orthogonal complement of Ω. For centered generating vectors v_i suppose the linear span of S^r v_i (r nonnegative integers) is dense in that complement. Set C(i,j,k)=⟨v_i,S^k v_j⟩. For 0<m≤M there is no spectrum below m on this complement precisely when every finite matrix with entries

    exp(−mτ) C(i,j,r+s) − C(i,j,r+s+1)

indexed by (i,r),(j,s) is positive semidefinite. Its quadratic form is that of exp(−mτ)I−S on the indicated span. Positivity extends by continuity and the spectral theorem converts it into the stated energy inequality. A nonzero vector whose ratio C(i,i,1)/C(i,i,0) is at least exp(−Mτ) also implies that the lower edge is at most M. Lattice correlators used here must converge at multiples of a *fixed physical* τ, with the time separation in steps diverging under refinement. Checking finitely many matrices yields tests, not the uniform theorem.

The independent assessment of the October 2026 submission credits it with constructing a Wightman theory as a scaling limit of four-dimensional Wilson theory for each compact simple gauge group. It explicitly leaves infinite-volume uniqueness and the mass gap open. [Assessment and submission history](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6).

The assessment's combined endpoint selects a scaling-limit family and exhibits a positive lattice probe. Its mass magnitude is inferred from a fixed-separation smeared two-point test under refinement. That predicate contains no lower bound on the whole Hamiltonian spectrum. The formal specification distinguishes the Wilson state from the selected pure phase. A future infrared estimate has to apply to the state used for reconstruction. [Pinned combined endpoint](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/checks/CombinedAcceptance.lean) · [Two-point predicate](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/checks/TwoPointPhysicalObservable.lean).

**Remaining obstruction.** No estimate here supplies the matrix inequalities on a dense family along the four-dimensional continuum trajectory while retaining a nonzero finite-energy excitation. A lower gap estimate by itself allows all excitations to escape to infinite physical energy. Neither the periodic sheets nor the bare holonomy separation settles the behavior of renormalized, physically smeared fields on that trajectory.

## Reproduce the checks

Run `python3 check_cells.py` from this directory. It checks all 486 plaquette positions in the period cell for the sheet count, boundary cancellation and edge ownership. On a reproducible noncommuting S3 link configuration it checks every partial gauge transformation at a corner, counts the incident mixed faces and verifies the character and orbit identities. These finite checks supplement the proofs. The [Lean project](lean/) gives its own theorem statements and toolchain. The continuum problem remains outside its verified scope.

The checker also builds the triangular plaquette coordinates used in the manuscript on tori of sides 3 through 6. For each new link it checks that all three other edges have already been assigned. The proof covers every integer side at least three. To rebuild the paper, run `tectonic mixed-loop-laws.tex` in [paper](paper/). The checked PDF and the standalone source are both included.

A [directional time-slice bound](time-slice.md) extends the physical-time diagnostic to arbitrary bounded spatial cylinder observables in Shen's semi-strong window. Tracking time-oriented marked plaquettes bounds the transfer spectral support in that sector independently of the observable's normalization.

## Cite

```bibtex
@misc{AbdulHadi2026MillsWardGap,
  author       = {Nazeeh Abdul-Hadi},
  title        = {From the energy density to the full vacuum gap},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-physics, commit 7b1196e005ca0e0e2be8f9eecfc1a80f99d78b27},
  url          = {https://github.com/nazeeh111/open-physics/tree/7b1196e005ca0e0e2be8f9eecfc1a80f99d78b27/problems/yang-mills-existence-mass-gap},
  note         = {Software Heritage: swh:1:dir:581e2a6beac2d94f751b1d181400630d9cb8eca2;origin=https://github.com/nazeeh111/open-physics;anchor=swh:1:rev:7b1196e005ca0e0e2be8f9eecfc1a80f99d78b27;path=/problems/yang-mills-existence-mass-gap/}
}
```
