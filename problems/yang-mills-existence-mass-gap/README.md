# P12 · Yang–Mills existence and mass gap

**Open, checked December 2, 2026.** Clay asks for a nontrivial four-dimensional continuum theory and a finite positive physical mass threshold for every compact simple gauge group. The results here test specific routes from lattice models. [Clay status](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) · [Jaffe and Witten, §§3–4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf).

## What the lattice comparison establishes

A partial gauge transformation at one corner of a loop gives a uniform bound on its holonomy law in terms of Haar measure when mixed plaquette couplings are bounded. The two paired couplings may grow arbitrarily. On an isotropic periodic Wilson lattice the elementary plaquette law instead concentrates at the identity at weak bare coupling. The total variation distance between these laws tends to one. This comparison even allows the anisotropic loop to be a growing simple mixed rectangle. It concerns bare loop variables. Renormalized observables could have different limiting behavior. For a fixed compact connected Lie group and faithful finite-dimensional unitary representation, separation holds even for mixed couplings bounded by b=o(β) when the isotropic reference volume is at least c log β sites. On every periodic side length at least three, b=o(β/(1+log β)) suffices. For k mixed corners separated by graph distance at least three, the distance of the loop law to Haar is bounded above by (1−exp(−32b))^k. The paper uses normalized Wilson defects. [Paper PDF](paper/mixed-loop-laws.pdf) · [LaTeX source](paper/mixed-loop-laws.tex).

Nazeeh Abdul-Hadi selected the Clay target, specified the same-theory physical-scale requirement and identified Shen's model for comparison. Codex agents developed, tested and wrote the arguments. This record makes no claim of a first proof in the literature.

## A cell construction that passes the classical test

Can a periodic arrangement of solvable plane models overcome the mismatch between the six bare quadratic coefficients? The answer to the classical cell test is yes. For axes numbered 1 through 4, give each oriented coordinate pair (i,j), i<j, its own family of sheets of period three. For each transverse k fix the coordinate modulo three to the rank (starting at zero) of (i,j) in the lexicographic list of pairs omitting k. Give plaquettes in those sheets weight B>0 and all others weight zero.

**Proposition.** The periodic Maxwell cell energy per site for constant prescribed curvature F is (B/9) times the sum of the six squared components of F, in the convention with no factor of one half. At the same time, in the finite rectangular free-box Wilson model at these couplings, all selected elementary plaquette traces are independent.

**Proof.** In each orientation nine of the 81 cell basepoints make one complete coordinate two-torus. For every periodic real edge cochain u the sum of its discrete curl over that sheet vanishes by cancellation of opposite boundaries. Expanding the squares of F+du therefore adds a sum of nonnegative squares to the energy at u=0. This proves the exact minimum including its normalization.

Two orientations with one shared direction have differing residues in the unique coordinate outside their union. Complementary orientations have no common edge direction. Parallel sheets are disjoint. Thus no link integral is shared between distinct sheets, even if two sheets meet at a vertex. In a free box each sheet is a rectangle. In one rectangle fix the tree comprising all horizontal links and the vertical links on the left boundary. Successive Haar changes of variables along tree edges set their holonomies to the identity in gauge-invariant integrals. Along each row of remaining vertical links the plaquettes are successive group increments starting at the identity. The triangular transformation from the links to these increments preserves product Haar by translation invariance. The Wilson density then multiplies by a separate class function of each plaquette. This proves independence of the traces; links outside sheets integrate to one. The box partition function is the single-plaquette partition function raised to the number of selected faces. ∎

The cell computation uses periodic *abelian linearized* curvatures. The probability assertion uses free boundaries and a compact gauge group. Periodic quantum sheets have global constraints. The vanishing coefficients leave uncontrolled modes, so the cell minimum supplies neither continuum compactness nor interacting quantum correlations. In particular, increasing B does not create a connected correlation between distinct selected plaquette traces in a free box. A candidate extension would have to couple the sheets and prove what survives at finite physical separation.

## From lattice decay to physical time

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
