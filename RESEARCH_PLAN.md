# Research source plan

Prepared 29 November 2026. Companion to `Research_Goals_Complete.md`.

This file supplies the descriptions, exact targets, binding definitions, resolution criteria and primary references. It is reference material for the goals, not another research task. Goal 00 stores the relevant section in each repository as `RESEARCH_PLAN.md`.

**Provenance:** These targets and source links are carried forward from the supplied research goals. This is a statement-and-scope plan, not a new verification that every problem remains open. Each executable goal requires a current status check. The reviews dated 11 December 2026 cover P1, P7 and P13–P16. A lack of a found solution would not establish that nobody else is working on a problem.

The listed result folders are defaults for new work. Existing folders containing the same investigation should be preserved and linked instead. Setup only stores the plans/goals and indexes; it need not create empty research folders.

## Physics — nazeeh111/open-physics

[Saari’s conjecture](#saari) is an additional celestial mechanics project with a proposed spatial four-body proof and independent checks.

[P3](problems/battery-locality/README.md) has a preprint proving the requested asymptotic order. [P2](problems/cqc-2x3/README.md) has a computer-assisted proof of the unrestricted inequality in a preprint. Partial results are available for P12, [P14](problems/seven-qubit-qutrit/README.md) and P17. [P15](problems/werner-projective/README.md) has a computer-assisted proof of Bell nonlocality at the specified visibility. [External proof review](#external-proof-review) covers two earlier questions and a new full-path claim. The original statements retain their IDs.

| ID | Research target | Default result folder |
| --- | --- | --- |
| [P2](#p2) | Complementary correlations for a qubit and qutrit | [`problems/cqc-2x3`](problems/cqc-2x3/README.md) |
| [P3](#p3) | Sharp locality dependence of quantum charging power | [`problems/battery-locality`](problems/battery-locality/README.md) |
| [P4](#p4) | Universal saddle-center birth of cycler families | `problems/cycler-family-birth` |
| [P5](#p5) | Subcriticality in reduced rotating convection | `problems/rotating-convection-subcriticality` |
| [P6](#p6) | Sharp bandwidth bound for inverse wave imaging | `problems/inverse-source-bandwidth` |
| [P8](#p8) | Universal qubit frustration-freeness cutoff | `problems/qubit-frustration-free-cutoff` |
| [P9](#p9) | Existence of an eleven-qubit code of dimension 33 and distance at least three | `problems/eleven-qubit-distance-three-code` |
| [P10](#p10) | Quantum capacity of the symmetric platypus channel | `problems/symmetric-platypus-capacity` |
| [P11](#p11) | Strong Holevo additivity for qutrit-to-qubit channels | `problems/qutrit-qubit-holevo-additivity` |
| [P12](#p12) | Yang–Mills existence and mass gap | `problems/yang-mills-existence-mass-gap` |
| [P13](#p13) | Two-qutrit isoentangled mutually unbiased bases | — |
| [P14](#p14) | Seven-qubit code for one logical qutrit | [`problems/seven-qubit-qutrit`](problems/seven-qubit-qutrit/README.md) |
| [P15](#p15) | Bell Threshold — two-qubit Werner locality at 69.2% | [`problems/werner-projective`](problems/werner-projective/README.md) |
| [P17](#p17) | Exact two-copy value of the quantum cloning game | [`problems/two-copy-cloning`](problems/two-copy-cloning/README.md) |

<a id="saari"></a>

## Saari’s conjecture for Newtonian gravity

**Question.** For every finite number of positive masses moving without collision in three dimensions, does a constant scalar moment of inertia about their center of mass force uniform rigid rotation?

**Resolution criterion.** Prove the implication for every body count and mass vector, or give a nonrigid orbit and prove constancy on an interval. Equality of any prescribed short list of derivatives does not suffice without a theorem that the list is long enough.

**Current work.** [The spatial four-body manuscript](problems/saari/paper/saari-four.pdf) proposes a proof for four arbitrary positive masses. Its complex boundary and pole arguments require independent review. [Lean 4](problems/saari/lean/README.md) covers the mechanical reductions, the 1.237 shell obstruction and two polynomial criteria. The unrestricted question remains open here for five or more bodies. The [validated examples](problems/saari/checks/jets/finite-jets.md) change shape and pass nineteen derivative tests before inertia changes at order twenty.

**Arbitrary body counts.** [Long contact and force bounds](problems/saari/paper/contact.pdf) constructs actual motions with vanishing inertia derivatives through order $4N-7$ at zero angular momentum for each $N\ge3$. A separate estimate excludes a neighborhood of the minimum normalized potential for $N\ge4$. [Lean](problems/saari/lean/Saari/Clusters.lean) verifies the near-equidistance obstruction for the centers of four tight groups. Both [numerical examples](problems/saari/checks/contact/README.md) have provably nonconstant inertia.

**Keeping affine relations.** For each choice of positive masses the [new argument](problems/saari/paper/affine.pdf) excludes a constant-inertia orbit through a generic spatial five-point template when it keeps the same affine relation. [From six on](problems/saari/notes/affine/fixed-affine.md), keeping all affine relations forces homothety without a scalar inertia assumption. From eight on the generic set works for all positive masses. [Lean 4](problems/saari/lean/Saari/AffineTest.lean) checks a separate individual rank criterion. [An estimate for complex forces](problems/saari/notes/affine/spatial-forces.md) gives rigidity up to six bodies under entire position continuation and generic masses. The unrestricted conjecture remains open.

**Measuring the whole shape.** A [single-instant theorem](problems/saari/paper/shape.pdf) verified in [Lean 4](problems/saari/lean/Saari/DistanceDerivatives.lean) detects rotation from the first four derivatives of all squared distances. [Three are insufficient](problems/saari/notes/continuation/triangle.md). Assuming constant inertia sharpens the [shape tests](problems/saari/notes/continuation/shape-turns.md). A separate [analytic estimate](problems/saari/notes/continuation/radius.md) limits how far a nonrigid constant-inertia orbit could continue in complex time without a singularity in a squared distance or its reciprocal.

**What one scalar reveals.** At every fixed positive mass vector with $N\ge4$, the [observation paper](problems/saari/paper/observation.pdf) proposes generic local recovery from inertia and its first $6N-10$ derivatives. Yet for open sets of masses a changing orbit can have equal inertia at any $6N-10$ prescribed times. [Exact checks](problems/saari/checks/contact/turning.md) include a seven-body state with 31 zero derivatives and full rank 33. The [low-rank analysis](problems/saari/notes/singular-observation.md) and [transverse collinearity bounds](problems/saari/notes/transverse.md) give separate restrictions on constant-inertia orbits.

**Ordered masses.** The [46-page manuscript](problems/saari/paper/hierarchy.pdf) proposes rigidity for any finite body count when each mass from the third onward is sufficiently small relative to its predecessor and all distances have a bounded ratio at one instant. The leading mass ratio is arbitrary. [Two certified rotations](problems/saari/notes/restricted/sites.md) demonstrate sharp body counts. A separate [relative speed bound](problems/saari/notes/pair-frequency.md) applies to arbitrary positive masses and all length ratios. The [proof guide](problems/saari/notes/restricted/README.md) describes the limiting cases and the remaining problem.

[Project](problems/saari/README.md) · [Illustrated guide](problems/saari/paper/inertia.pdf) · [Prior research](problems/saari/PRIOR.md) · [Proof map](problems/saari/notes/geometry/README.md) · [Verification](problems/saari/VERIFY.md)

<a id="kelvin"></a>

## Kelvin’s problem and collective stability

Minimize mean full boundary area over partitions of three-dimensional Euclidean space into equal volumes. Normalize each volume to one. A shared wall contributes to both cells. Include nonperiodic and disconnected competitors, using relative perimeter per volume in growing windows.

The construction milestone is an independently certified upper endpoint below 5.28833 or a subsequent better benchmark. Global resolution would also require a lower bound covering all competitors. [Kelvin Atlas](https://nazeeh111.github.io/open-physics/) explores the geometry. The [research files](problems/kelvin/README.md) include a rational construction above the milestone, a lower bound, finite approximation and an all-frequency local comparison conditional on the [specified hypotheses](problems/kelvin/references/jeong.md). Global optimality remains open.

The starting points are [Weaire and Phelan](https://doi.org/10.1080/09500839408241577), [Jeong on discrete repeats](https://hexagonmath.org/2612.00384v1) and [Jeong on the fixed torus](https://hexagonmath.org/2612.02396v2).

<a id="quantum-ruler"></a>

## Spatial entanglement in quantum magnets

[Quantum Ruler](problems/quantum-ruler/README.md) asks which spatial restrictions on a pure-state decomposition survive a measurement. Allow arbitrary entanglement within a permitted group, arbitrary classical correlations between groups and different partitions for different members of the mixture. In the ladder problem test even the null that only the two entire legs are required.

The [first paper](problems/quantum-ruler/docs/quantum-ruler.pdf) bounds complete rectangles and two-spin marginals separately. A [physical counterexample](problems/quantum-ruler/docs/limits.md) leaves the data-only question open for the selected DIMPY peaks. The target for a direct test is a [calibrated odd-to-even contrast](problems/quantum-ruler/docs/experiments.md) with a simultaneous upper limit on all missing even weight. The uniform gap question in [P16](#p16) is separate.

A second [DIMPY experiment](problems/quantum-ruler/docs/plateau.md#two-spectral-shapes-for-dimpy) allows the two parity channels to have different gains. Bound the elastic and missing low-energy signal in each channel at the same temperature and validate the even first moment. The two existing peak constraints do not decide this test.

For BPCB, validate one upper magnetization limit inside the reported plateau and bound the total width of terms outside the leg and rung model. The [two-field test](problems/quantum-ruler/docs/plateau.md#two-fields) removes both exchange estimates under a stronger geometry assumption. It needs two calibrated readings on the same axis and independent bounds on anisotropy and coupling between ladders. For reduced intervals, the [two-mean test](problems/quantum-ruler/docs/interval.md) requires simultaneous spin calibration. The [research assessment](problems/quantum-ruler/docs/research-status.md) specifies what observations would change each verdict.

For [Yb₂Be₂SiO₇](problems/quantum-ruler/docs/revival.md) resolve the orientation first. At 0.4 K in zero field, the two fits predict opposite signs for a difference of polarized intensities at equal momentum magnitude. Bound the contributions from all other displacements. A separate two-field test would count how many of the same physical bonds must pass through separability. It needs matched sampling and control of the individual paths.

The [cut bound](problems/quantum-ruler/docs/cut.md) counts how many spins of a single group must lie on each side of a prescribed partition. Match spin directions and momentum kernels. Verify the full-period normalization or an absolute standard before converting a crossing into a site count.

For [copper nitrate](problems/quantum-ruler/docs/scan.md) recover the low-energy background near 0.194 meV and the resolution near 0.4 meV. Under the reference response, gain 0.8894 permits independent pairs and gain 0.8898 demands a group of four or more spins. The latter test requires a matched three-axis trace. Independent energy errors of 0.0015 meV raise its sufficient gain to 0.928.

The [second paper](problems/quantum-ruler/docs/bonds.pdf) asks which of the same physical spin pairs must have lost entanglement on warming. A reduction needs their sampling weights and either a warm measurement of variation or controlled thermal interactions. [Verify the cases](problems/quantum-ruler/docs/reproduce.md) from `problems/quantum-ruler/`.

<a id="parallel-qsp"></a>

## Optimal direct factorization for parallel QSP

**Additional question, 24 December 2026.** [Martyn, Rossi, Cheng, Liu and Chuang](https://doi.org/10.22331/q-2025-08-27-1834) ask about the measurement cost of directly factoring a generic polynomial. For a real polynomial $R$ of degree $2D$, nonnegative on the entire real line and normalized on $[-1,1]$, minimize $\prod_j\|F_j\|_\infty$ subject to $R=\prod_j|F_j|^2$ and $\deg F_j\le\lceil D/k\rceil$. Does this worst minimum grow at most polynomially in $D$ for two threads?

**Research priority.** The [direct factorization study](problems/parallel-qsp/README.md) is the main investigation of the unrestricted two-thread problem. Its next target is to bound the worst minimum divided by $\sqrt D$, or to prove that this ratio grows. The [endpoint profiles](problems/parallel-qsp/tradeoffs/profiles/README.md) and [fixed-support theorem](problems/parallel-qsp/tradeoffs/leading/README.md) provide starting points. The [tradeoffs study](problems/parallel-qsp/tradeoffs/README.md) develops the complementary questions of many factors, reusing a split across groupings, degree slack and [what a single count inequality can certify](problems/parallel-qsp/tradeoffs/quota/README.md). Both studies use the same scalar model. A bound for a particular certificate need not determine the optimal cost.

**The unrestricted two-thread exponent, 1 January 2027.** The [circle argument](problems/parallel-qsp/paper/circles.pdf) gives $D^{1/2+o(1)}$ for the worst minimum. Complex roots may have any heights, separations and multiplicities. For each $\varepsilon>0$ the upper bound is $C_\varepsilon D^{1/2+\varepsilon}$. The [proof guide](problems/parallel-qsp/paper/circles.pdf#page=3) explains how the choice of integer counts near isolated maxima works. The next question is whether a single constant times $\sqrt D$ always suffices. At $k>2$ the general exponent also remains open.

**Leading constant under a loss condition, 2 January 2027.** Write $\mathcal L$ for the natural logarithm of the product of the linear-factor norms divided by the amplitude norm, using monic factors and amplitude. The [loss theorem](problems/parallel-qsp/paper/loss.pdf) gives the limiting worst coefficient of $\sqrt D$ for $\mathcal L\le D^\delta$ at every fixed $0<\delta<2/3$. It is an attained maximum over finite endpoint lists, with no effective cutoff or numerical evaluation yet. For $\mathcal L=D^{\eta+o(1)}$ and $0<\eta<1$, retaining the one-half exponent requires $\eta=2j/(2j+1)$ with $j\ge1$ integral. Whether those exceptional values can occur and what happens at exponent one remain open. The [finite check](problems/parallel-qsp/limits/) covers even and odd degrees with up to 65,537 distinct roots.

The [two-probe paper](problems/parallel-qsp/paper/probes.pdf) and [complete benchmark](problems/parallel-qsp/probes/README.md) give a finite certificate for filters peaking inside the interval. A five-entry table proves the optimum even after one root pair moves enough to defeat every single multiplier bound. The restriction to two probes has an explicit counterexample in Section 2.1. This closes that finite comparison without changing the target for the unrestricted leading factor.

The [endpoint algorithm](problems/parallel-qsp/ratios/) gives exact minima for four spectral heat filters. For 126 distinct roots there are more than $10^{36}$ unordered splits. The optimum takes the stated ideal trial budget from 226,262 for alternating assignment to 86,577. The positive mixture uses 73,780. A [cosine target](problems/parallel-qsp/tones/) gives the opposite preference in its specified dictionary. These are theoretical bounds. [Lean](problems/parallel-qsp/lean/) covers the endpoint algorithm's mathematical test and selected parts of the circle proof.

**Earlier results.** The [preprint](problems/parallel-qsp/paper/direct.pdf) answers yes for every fixed $k$. The logarithm of the worst minimum has sharp order $k\log(1+D/k)$ uniformly for $D,k\ge2$. A [second preprint](problems/parallel-qsp/paper/endpoints.pdf) improves the two-thread upper bound from $400\lceil D/2\rceil^2$ to $O_\varepsilon(D^{1+\varepsilon})$ for every $\varepsilon>0$. For arbitrary roots the [third preprint](problems/parallel-qsp/paper/quantitative.pdf) proves $D^{k-1}(\log(10D))^{C_k}$ at fixed width. For two threads the upper bound becomes $D^{1/2+o(1)}$ when there are $o(\sqrt{\log D/\log\log D})$ distinct locations. The [new optimization certificates](problems/parallel-qsp/countcuts/) use binary multiplicities. Four locations force $(3.68343057\ldots+o(1))\sqrt D$. If every root has distance at least $D^{-1/2}$ from the interval, a separate estimate gives $O(\sqrt D)$ with arbitrary multiplicities. A fixed bound of at least two on the number of root types gives sharp order $\sqrt D$. A separate argument gives a power strictly below one for arbitrary real zeros and allows nonreal zeros in two ranges of angular height. If all angular heights are at most $D^{-1+\alpha}$ and angular gaps are at most $D^{-1/2+\alpha}$ including the ends, it gives $O(D^{1/2-\kappa})$ for some absolute $\alpha,\kappa>0$. The [certified optimizer](problems/parallel-qsp/software/README.md) and [Lean proofs](problems/parallel-qsp/lean/README.md) have different scopes.

The [fourth preprint](problems/parallel-qsp/paper/energy.pdf) proves $K_2\le D^{1-\beta+o(1)}$ for $0<\beta<1$ when every angular interval of length $g=D^{-\beta+o(1)}$ contains at least $cDg$ roots of angular height at most $g$. The remaining roots are arbitrary. It also gives exact direct and signed word optima for normalized nonnegative even quartics in $T_m$. The [thirteen compressed examples](problems/parallel-qsp/quartic/) include nine expanded controls.

The [fifth preprint](problems/parallel-qsp/paper/stability.pdf) proves a worst-case change of order $\min(\log D,D\delta^{1/(2D)})$ in log cost at uniform distance $\delta$. When we may choose the nearby polynomial, the two-thread cost is at most $C_\eta(1+\log(1/\delta))^{1+\eta}$ for any fixed $\eta>0$, independently of $D$. The exact cost is $O(\sqrt D)$ under a bounded peak-region penalty. The [60 checked examples](problems/parallel-qsp/rings/certified.csv) include exact direct optima, uniform errors, trace bias and ideal measurement costs.

The [sixth preprint](problems/parallel-qsp/paper/windows.pdf) gives $D^{11/13+o(1)}$ if the number $r$ of distinct sites or [markers](problems/parallel-qsp/markers/) satisfies $\log r=o(\sqrt{\log D})$. With roots also bounded away from both ends, it gives $D^{1/2+o(1)}$. The [eleven Gaussian cases](problems/parallel-qsp/reflection/) have certified minimizing splits through degree 108. In the largest case the trial guarantee favors direct factorization over all signed parallel Chebyshev words, and a mixed schedule allowing serial contractions does better still.

**How should repeated roots be split?** The [Chebyshev paper](problems/parallel-qsp/paper/powers.pdf) treats $T_m^{2p}$ at even order $m$ with odd $p$. Its optimal product of norms exceeds $4.789267949\ldots$ by order $m^{-2}+p^{-1/2}$. The triangular split becomes optimal on the full interval at scale $m^4$. There is also an exact signed comparison at the same cap for $p\ge7$. [Certificates and replay](problems/parallel-qsp/powers/)

**Which varying complex heights are covered?** The [height theorem](problems/parallel-qsp/paper/lift.pdf) gives the sharp two-thread power for a Lipschitz graph of absolute imaginary parts with constant below one. It also permits independently shrinking those heights by subpower factors. The [20 exact choices](problems/parallel-qsp/lift/) include a paired heat family and an example with unit cost outside the sufficient condition. A local classification via the thin obstacle problem applies to all root lists. The circle argument extends the exponent to a global assignment for arbitrary roots.

**What if every root lies on the interval?** The [one-half exponent](problems/parallel-qsp/paper/angles.pdf) gives $D^{1/2+o(1)}$ without a spacing assumption, including angular heights at most $D^{-1+o(1)}$. Even on the interval, an absolute square-root bound remains open. The [slope calculation](problems/parallel-qsp/edges/) gives relative bounds on the log cost for centered, two-sided filters near the endpoints. The [independent example](problems/parallel-qsp/software/edge_eight.py) rules out exact slope minimization as a general solution for these filters.

**How large is the leading constant?** [Sharp costs and short optimality certificates](problems/parallel-qsp/paper/packets.pdf) reduces the limit for a fixed number of exceptions outside $|\Re z|\le1/\sqrt2$ to an optimization on two short lists. Three to five exceptions give the exact coefficient $3.68343057\ldots$ of $\sqrt D$. The [four-pair certificates](problems/parallel-qsp/packets/) also apply to some inputs with many distinct locations. The next unresolved step is a uniform argument when the exception count grows. The general [power saving](problems/parallel-qsp/tradeoffs/saving/saving.pdf) still leaves a gap.

**What does a small sublist guarantee?** In the [angular mesh theorem](problems/parallel-qsp/paper/mesh.pdf) a root has the form $\cos(\phi+i b)$. It suffices that some representatives have $|b|\le g$ and gaps of at most $g$ over $[0,\pi]$. For $1/D\le g\le1$ the bound is $C_k(Dg)^{k-1}\log^{C_k}(10Dg)$. A mesh on the scale $1/\sqrt D$ gives the desired two-thread power up to logarithms. The general two-thread problem is to control large values even without a mesh at this scale.

**Which representation saves trials?** The [cosine study](problems/parallel-qsp/paper/waves.pdf) identifies the critical bias for mixtures of squared Chebyshev words and serial polynomials. For even targets at fixed $k$, below that threshold, the largest ratio of their squared outcome bound to the direct one has order $D$ even with serial degree proportional to $D$. The result concerns the estimator model. The [Gaussian example](problems/parallel-qsp/combs/) gives an explicit reversal.

**How many places need control?** The [interval count paper](problems/parallel-qsp/paper/spread.pdf) proves $K_2\le D^{5/6+\epsilon}r^{C_\epsilon}$ for every fixed $\epsilon>0$. If $r=D^{o(1)}$ this gives upper exponent $5/6+o(1)$, improving to $1/2+o(1)$ if the roots also stay a fixed distance from both endpoints. One may count distinct roots or use the smaller number of markers needed to meet the test intervals, with a minimum of two. The [interval chains](problems/parallel-qsp/orbits/) prove that Chebyshev inputs can need a linear count. The later circle argument removes the count assumption.

**What does an extra degree buy?** For $T_m^{2p}$ the [unequal degree paper](problems/parallel-qsp/paper/mismatch.pdf) proves a limit of $4.7892679\ldots$ for any positive degree difference $o(m)$ as $m,p$ grow. This covers the tight cap when both are odd. It gives a sharp equivalent when the smaller degree is $o(m)$, and matching orders for every fixed number of prescribed positive degrees. The [verified search](problems/parallel-qsp/mismatch/) handles high multiplicities, including $10^{22}+1$. At the nominal two-thread cap it is possible to say exactly when a single direct product beats the optimal signed Chebyshev expansion in the stated sampling rule. The sole strict direct win on these powers is $m=3,p=1$.

The original paper already gave polynomial measurement bounds via sums of basis terms. [Muramatsu, Senda and Kawachi](https://ken.ieice.org/ken/paper/20261105y2a6/eng/) reported numerical results for sampled factorizations. The [prior-work check](problems/parallel-qsp/PRIOR.md) distinguishes those results, classical inequalities for prescribed factors and the separate [multivariable synthesis question](#mqsp).

**Root geometry, 28 December 2026.** The [illustrated guide](problems/parallel-qsp/tradeoffs/guide/guide.pdf) shows how root grouping changes joint success. With at most [three distinct locations](problems/parallel-qsp/tradeoffs/rates/rates.pdf) the sharp power of $q$ is $\lfloor k^2/4\rfloor/k$. For [roots in a vertical strip](problems/parallel-qsp/tradeoffs/strip/strip.pdf) of half-width $1/\sqrt2$ every subproduct peaks at an endpoint and the exact worst cost is known. Allowing up to $m=O(k)$ roots outside raises the power to $r(k-r)/k$ with $r=\min(m,\lfloor k/2\rfloor)$. A separate [divisor problem](problems/parallel-qsp/tradeoffs/shifts/shifts.pdf) gives the price of moving a prescribed number of degrees under a packing assumption. The [verification record](problems/parallel-qsp/tradeoffs/AUDIT.md) distinguishes the proofs from the computational studies.

**Four locations and logarithmic moments, 29 December 2026.** For $k$ factors of degree $q$, the sharp power $\lfloor k^2/4\rfloor/k$ holds for [up to four moving complex sites](problems/parallel-qsp/tradeoffs/clusters/clusters.pdf), with a multiplicative allowance $C^k$. For $s$ sites at fixed $s,k$, [the first $2s-2$ scaled cosine coefficients](problems/parallel-qsp/tradeoffs/moments/moments.pdf) of the log modulus give polynomial control. For [four sites with just five coefficients](problems/parallel-qsp/tradeoffs/pressure/pressure.pdf) the sharp order changes to exponential. The power for unrestricted roots remains open at $k>2$.

**Optimal allocations and unused capacity, 29 December 2026.** The [three-site search](problems/parallel-qsp/tradeoffs/triangles/triangles.pdf) groups equal-degree factors into at most three rows of counts and certifies the optimum with up to six row norms. The [hidden-site comparison study](problems/parallel-qsp/tradeoffs/hidden/hidden.pdf) quantifies the value of learning the locations. The [cap theorem](problems/parallel-qsp/tradeoffs/caps/caps.pdf) distinguishes three sites from four when a slot holds more than three quarters of the total degree but cannot hold the whole polynomial. The [moving-site bounds](problems/parallel-qsp/tradeoffs/sites/sites.pdf) and [two-factor estimates](problems/parallel-qsp/tradeoffs/markers/markers.pdf) extend the sharp power under stated concentration conditions. These results concern restricted root configurations.

**Certified allocation and measured data, 29 December 2026.** The [unified command](problems/parallel-qsp/tradeoffs/factor/README.md) chooses a solver, resumes interrupted searches and checks certificates. There is a [universal assignment at two locations](problems/parallel-qsp/tradeoffs/near/near.pdf). [Count restrictions](problems/parallel-qsp/tradeoffs/radius/radius.pdf) can force a polynomial loss. [Lattice reduction](problems/parallel-qsp/tradeoffs/prices/prices.pdf) handles binary multiplicities with a fixed number of count variables. Three studies of a spectral window distinguish [unbiased single-trial estimation](problems/parallel-qsp/tradeoffs/single/single.pdf), [adaptive trials with or without a cycle sign on failure](problems/parallel-qsp/tradeoffs/readout/readout.pdf) and [the information in success alone](problems/parallel-qsp/tradeoffs/bits/bits.pdf). All statistical bounds refer to explicit observation models.

**Uniform bounds and copy complexity, 30 December 2026.** [Balanced factors](problems/parallel-qsp/tradeoffs/saving/saving.pdf) save a fixed power of the degree at every width. [Counting nearby roots by angle](problems/parallel-qsp/tradeoffs/scales/scales.pdf) yields a corresponding power saving in the logarithm of the required precision, preserving degree and normalization. The [linear case](problems/parallel-qsp/tradeoffs/linear/linear.pdf) admits an exact answer at every tolerance. A [prescribed common factor](problems/parallel-qsp/tradeoffs/weight/weight.pdf) can be expensive even when free assignment costs one. Two studies compare [joint blocks](problems/parallel-qsp/tradeoffs/blocks/blocks.pdf) with [unrestricted measurements on copies](problems/parallel-qsp/tradeoffs/copies/copies.pdf). The finite lower endpoint is formalized. The general degree exponent and the gate cost of large joint measurements remain open.

**Sharp special cases and mixtures.** A [two-location optimizer](problems/parallel-qsp/tradeoffs/twosites/twosites.pdf) reduces the hardest multiplicity to neighboring counts. With [few nearby roots](problems/parallel-qsp/tradeoffs/duality/duality.pdf), two factors give sharp degree powers $1/2$ near the endpoints and $1/4$ away from them. [Moving prescribed roots](problems/parallel-qsp/tradeoffs/moves/moves.pdf) can lower the cost to one. For affine slots, compare [positive mixtures](problems/parallel-qsp/tradeoffs/positive/positive.pdf), [signed sums](problems/parallel-qsp/tradeoffs/signedcost/signedcost.pdf) and [one or more spare slots](problems/parallel-qsp/tradeoffs/spares/spares.pdf). The finite worst target with spare slots remains open.

**Which inputs attain the lower power?** Extending the [interval result](problems/parallel-qsp/paper/angles.pdf) to the full line, the [real-zero theorem](problems/parallel-qsp/tradeoffs/realroots/realroots.pdf) closes the exponent gap for two factors with all zeros real. [Separated centers](problems/parallel-qsp/tradeoffs/cones/cones.pdf) cover certain nonreal clusters, and [the four-site calculation](problems/parallel-qsp/tradeoffs/leading/leading.pdf) identifies the exact worst family at all sufficiently large even degrees. [Exterior sectors](problems/parallel-qsp/tradeoffs/exterior/exterior.pdf) give a matching exponent at arbitrary width. Two further studies compare [both endpoints together](problems/parallel-qsp/tradeoffs/paired/paired.pdf) and identify when [movable groups of roots](problems/parallel-qsp/tradeoffs/graded/graded.pdf) reduce the rounding cost. A sharp leading constant for arbitrary real roots remains open.

**What changes with many factors?** For real roots the [many-factor upper bound](problems/parallel-qsp/tradeoffs/manyreal/manyreal.pdf) reduces the coefficient of $k\log q$ to $1/3+o(1)$ as both parameters grow. A [weighted construction](problems/parallel-qsp/tradeoffs/game/game.pdf) improves the unrestricted lower base from $64$ to $66.43$, keeping the known lower power of $q$. A [fixed-support bound](problems/parallel-qsp/tradeoffs/cutoff/cutoff.pdf) limits the length and location of relevant endpoint lists. For arbitrary complex roots the [recursive argument](problems/parallel-qsp/paper/circles.pdf#page=45) gives an upper coefficient $1/2$. The optimal coefficient is unknown in both cases.

**Where is the remaining gap?** For arbitrary complex roots the [simultaneous comparison](problems/parallel-qsp/tradeoffs/frontier/README.md) gives the upper coefficient $1/3$ at any joint growth rate. Reaching it would require a log cost $q^{1+o(1)}$ per slot when separating the individual linear factors and at least one root within $q^{-1+o(1)}$ of an endpoint or closer. The [real-root refinement](problems/parallel-qsp/tradeoffs/radial/README.md) rules it out for every real list. Whether any unrestricted family forces a coefficient greater than $1/4$ remains open. The [Lean companion](problems/parallel-qsp/tradeoffs/frontier/lean/README.md) verifies the finite maxima used by the proof.

**Which classes have an exact answer?** The [endpoint result](problems/parallel-qsp/tradeoffs/alignment/README.md) locates the sharp initial interval under a cap on the loss from separating the individual roots. Determine the next correction in the intervening range. [Ordered repeated roots](problems/parallel-qsp/tradeoffs/weighted/README.md) give a different exact class. For unrestricted complex roots the [necessary conditions](problems/parallel-qsp/tradeoffs/terminal/README.md) force sparse distance bands and a residue of two thirds at one end if the joint upper coefficient is approached. An example satisfying those conditions would still need a matching lower bound for all assignments.

**Can we predict when the lower power is sharp?** The [large-value criterion](problems/parallel-qsp/tradeoffs/peaks/peaks.pdf) gives the sharp powers under hypotheses on the maxima of the limiting logarithmic potential, including seven isolated peaks with the stated endpoint condition. There is also a [bound with whole intervals of maxima](problems/parallel-qsp/tradeoffs/plateau/plateau.pdf). For complex roots, [variable heights](problems/parallel-qsp/tradeoffs/curves/README.md) and [small displaced populations](problems/parallel-qsp/tradeoffs/displaced/README.md) give further sharp classes. A [real replacement](problems/parallel-qsp/tradeoffs/transport/README.md) controls each fixed split in expectation. Optimizing the real splits independently can break the required probabilities. For more than two factors the general complex power remains open.

**How hard is a certificate?** One question about the count in a group of roots gives two classes of allocations. Test each class at one pair of points. The [best such lower bound](problems/parallel-qsp/tradeoffs/quota/quota.pdf) is computable in polynomial time at equal or consecutive degrees, or for all real roots. Deciding whether it can exceed one is NP-complete when arbitrary prescribed degrees and two fixed nonzero imaginary parts are allowed. This concerns the certificate. [Two independent solvers](problems/parallel-qsp/tradeoffs/quota/README.md) check the balanced case.

**Can the degree be misleading?** Let $U=\sum_z(1+|z|)^{-2}$ count amplitude zeros with multiplicity. At degree $kq$, the [worst log cost subject to $U\le u$](problems/parallel-qsp/tradeoffs/compression/README.md) has order $k\log(1+\sqrt{u/k})$ for $0<u\le kq$. For two factors with common cap $D-m$ and $\alpha=m/D\in(0,1/2]$, it has order $\alpha\sqrt u+(\alpha u)^{2/3}$ on $0<u<1/169$. The extra term matters when the cap approaches the full degree.

**Two quadratic slots.** The [short paper](problems/parallel-qsp/tradeoffs/quadratic/two.pdf) gives the unrestricted worst costs $3.355301397608\ldots$ and $6.639239662064\ldots$ for degrees six and eight. A single reflected pair of extremizers occurs at each degree. At degree eight the log cost of the exact maximizer drops on the scale $\eta^{1/6}$ with additive tolerance $\eta$. The worst cost after redesign drops only on the scale $\eta^{1/3}$. The [finite study](problems/parallel-qsp/tradeoffs/quadratic/README.md) checks the responses, their errors and all pairings. The sharp general power of $q$ at fixed width above two remains open.

**Accuracy and measurement, 27 December 2026.** How does the answer change with a free degree cap $q$, approximation or access to all outcomes? The [tradeoffs preprint](problems/parallel-qsp/tradeoffs/paper/tradeoffs.pdf) proves sharp orders for the logarithmic cost of exact, additive and relative approximation throughout $D\le kq$. A single polynomial can force a polynomial loss for every nontrivial split. At $D=kq$ a finite version of the endpoint correction gives $W(k,q)\le[q(\log(4q))^C]^{k-1}$ uniformly in the width. The paper also determines the limiting exponential base at fixed $q$. If every $r<k$ factors in one assignment share a maximum, the worst log cost has order $(kq/r^2)\log(2r)$ for $q\ge r$, and is zero below that threshold. At fixed small statistical error and fixed confidence the minimax round count has order $1+D^2/(kq^2)$ under specified local polynomial measurements and cyclic tests. This estimate is specific to that access model. For Gaussian approximation at near-best scalar accuracy, the optimal single-product multiplier for even $kq$ grows as $\exp(\Theta(\sqrt{kq}))$ at cap three, stays bounded at two and tends to one at each fixed higher cap. [Exact finite cases](problems/parallel-qsp/tradeoffs/counts/peak/study.csv) · [Results and credit](problems/parallel-qsp/tradeoffs/README.md) · [Factorizer](problems/parallel-qsp/tradeoffs/software/README.md) · [Verification](problems/parallel-qsp/tradeoffs/AUDIT.md).

<a id="mqsp"></a>

## A48 · Single-entry synthesis in multivariable QSP

**Additional question, 20 December 2026.** [Qingyun Qian’s exact formulation](https://github.com/OpenRSI-Foundation/physics-commons/issues/4138) asks which Laurent polynomials $P$ occur at a prescribed length in the single-qubit model of [Ito et al., §5](https://arxiv.org/abs/2410.02332). The input omits the other entry.

Physics Commons closed the proposal on 21 December 2026. [Schuture’s review](https://github.com/OpenRSI-Foundation/physics-commons/issues/4138#issuecomment-7920076756) gives the finite reduction to divisors and specified-pair tests. The [preprint](problems/multivariable-qsp/paper/projection.pdf) fixes the shift and proves a sharp bound on the candidate list. It gives exact recovery for algebraic inputs and an obstruction that excludes all partners of one norm-completable polynomial. The [Lean proofs](problems/multivariable-qsp/lean/README.md) establish the single-entry equivalence by both greedy reduction and an independent branching search. They also verify the norm identity and impossibility at every length for the bidegree $(2,2)$ example. The [solver and verifier](problems/multivariable-qsp/checks/README.md) implement the smaller list and replay its certificates. The separate request in [A48](https://open-quantum-problems.vercel.app/p/A48) for a nonalgorithmic description of all pairs remains open here. [Statement comparison and credits](problems/multivariable-qsp/PRIOR.md).

## Minimum real Kochen–Specker sets in three dimensions

Find the smallest family of distinct lines through the origin that admits no choice of exactly one line from every orthogonal triple with at most one chosen line in each perpendicular pair. Count opposite directions once.

The [proofs and checks](problems/kochen-specker/README.md) give independent bounds of 26 and 31. The [audit](problems/kochen-specker/AUDIT.md) explains why verifying individual obstructions does not certify the entire search. A resolution needs both an exact construction and complete exclusions at every smaller order.

## External proof review

| ID | Research target | Scope of the external claim |
| --- | --- | --- |
| [P1](#p1) | Sharp six-basis entropy bound in dimension five | All states, including mixtures |
| [P7](#p7) | Full rank of quantum-walk average mixing | Primitive distance-regular graphs on at least three vertices |
| [P16](#p16) | Rung to Rail — uniform gap of the two-leg spin-½ Heisenberg ladder | Revised theorem for the full interval |

## Problem statements

<a id="p1"></a>

### P1. Sharp six-basis entropy bound in dimension five

**Result folder:** `problems/mub-entropy-d5`.

**Question.** For every density matrix $\rho$ on $\mathbb C^5$, is the sum of Shannon entropies over the following six mutually unbiased bases at least

```math
V_5=6+5h_2\!\left(\frac{5+\sqrt5}{10}\right)?
```


**Exact bases.** Let $\omega=e^{2\pi i/5}$, $F_{xy}=\omega^{xy}/\sqrt5$, and $D_{xx}=\omega^{x^2}$, with $x,y\in\{0,1,2,3,4\}$. The bases are the computational basis and the columns of $D^aF$ for $a=0,\ldots,4$. For a basis $B=(b_j)$,

```math
p_B(j)=\langle b_j|\rho|b_j\rangle,\quad
H(B|\rho)=-\sum_jp_B(j)\log_2p_B(j),\quad
h_2(p)=-p\log_2p-(1-p)\log_2(1-p),
```

with $0\log0=0$.

**Resolution.** A universal bound or an explicit legal density matrix with rigorously certified strict violation settles the target. The state $(|0\rangle-|1\rangle)/\sqrt2$ attains the candidate value identified in the supplied plan and is the baseline. A two-component theorem, local minimum or numerical search does not establish the global bound. The linked dimension-four work is related evidence, not a solution of the dimension-five question.

**Sources:** [Open Quantum Problems PN4](https://openquantumproblems.com/np/PN4); [original entropy paper](https://arxiv.org/abs/1701.04304); [related dimension-four research record](https://github.com/jpbruneton/open_quantum_problems/tree/main/research/entries/complete-mub-entropy-ququart).

**External proof review · 11 December 2026.** [Theorem 1 of the 7 December note](https://openquantumproblems.com/research/six-mub-entropy-ququint.pdf?v=2026-12-07), by Astra and Opus 5.5 under Jean-Philippe Bruneton’s direction, claims exactly $V_5$ for all density matrices and every complete set of six bases in dimension five. Its standard set is the computational basis and the five $D^aF$ bases above. The equality family includes the stated two-coordinate vector.

The argument uses a local analytic estimate and an integer interval certificate on the rest of a symmetry-reduced pure-state domain. Concavity extends the lower bound to mixtures. The [source and checks](https://github.com/jpbruneton/open_quantum_problems/tree/03e55ede9994d3e502ec5e6ffd0287cd8e22dae6/research/entries/six-mub-entropy-ququint) supersede the earlier restricted dimension-five calculations. The [catalogue](https://openquantumproblems.com/new-research) reports a replay and awaits independent assessment. The statement matches P1 in full. This repository has not audited the domain coverage or replayed the certificate.

<a id="p2"></a>

### P2. Complementary correlations for a qubit and qutrit

The [print edition](problems/cqc-2x3/paper/cover.pdf) includes the all-rank theorem on page 2, the map of proof regions on page 6 and a worked slice of the finite calculation on page 27. [Check one density matrix of each rank](problems/cqc-2x3/README.md#check-all-six-ranks) with Python.

[Six-page guide](problems/cqc-2x3/paper/reader.pdf) · [Results and scope](problems/cqc-2x3/README.md) · [Full proof](problems/cqc-2x3/paper/cover.pdf) · [Bundled LaTeX and certificates](problems/cqc-2x3/paper/arxiv/cover.tar.gz) · [Replay](problems/cqc-2x3/checks/cover/README.md) · [Lean 4](problems/cqc-2x3/lean/Cover.md)

**Question.** For every density matrix $\rho_{AB}$ on $\mathbb C^2\otimes\mathbb C^3$, and every pair of local mutually unbiased orthonormal projective bases $Q_A,R_A$ and $Q_B,R_B$, is

```math
I(Q_A:Q_B)+I(R_A:R_B)
\le S(\rho_A)+S(\rho_B)-S(\rho_{AB})?
```


**Definitions.** The left-hand quantities are classical mutual informations of the respective joint measurement outcomes. The right-hand terms are von Neumann entropies. All logarithms use base 2. Mutual unbiasedness is required within each subsystem's pair; the quantifier includes all mixed and entangled states and all legal basis pairs.

**Resolution.** A universal proof or a rigorous strict violation settles the question. A computational counterexample must certify positivity, trace one, valid basis and MUB conditions, and error bounds for the entropy comparison. Product states or a selected state family do not exhaust the target.

**Affirmative answer in a preprint, 24 December 2026.** [Theorem 1.1](problems/cqc-2x3/paper/cover.pdf) proves the inequality for every allowed state and basis pair, including singular states. It characterizes equality by products and exact records in one setting. Theorem 1.2 bounds the gap by conditional variances. Corollary 8.3 gives a positive fraction of quantum mutual information when both qubit measurements are biased. The proof combines analytic reductions with rational comparisons on 1,753 rectangles and a supporting-plane argument. [Verification](problems/cqc-2x3/checks/cover/README.md) includes the finite checks. External peer review is outstanding.

**Catalogue review, 26 December 2026.** [Open Quantum Problems, PN5](https://openquantumproblems.com/np/PN5) lists the claimed positive solution and reports a successful rerun of the archived verifier. The [scope of the review](problems/cqc-2x3/PRIOR.md#catalogue-review-26-december-2026) distinguishes the paper calculation from later Lean proofs.

**Formal verification is ongoing.** Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed the arguments, computations and Lean proofs in coordinated sessions. The [one-table test](problems/cqc-2x3/paper/price.pdf) is a separate sufficient criterion when only one joint measurement distribution is known.

**How many rectangles are necessary?** For the original cover with the central triangle, 104 is optimal at the closed purity threshold 0.56412823667516485. The [selection paper](problems/cqc-2x3/paper/selection.pdf) gives 11, 13 and 14 maximal pairs of bias bounds for three successive regions. In the [1,049-row region](problems/cqc-2x3/lean/Horizon.md), 959 rectangles suffice for all fourteen tests together. The full rectangle region has 48 maximal pairs. With the supporting-plane test and the analytic end regions, 1,751 of 1,753 rows suffice for the unrestricted sign. The [reduced Lean theorem](problems/cqc-2x3/lean/Budget.md) proves this implication with a premise on those rows. The converse for this proof method uses rational interval checks.

**What Lean proves.** Score the qubit outcomes $+1,-1$ and order the two absolute means $x\le z$. At every rank the inequality and equality cases hold for a [fair qubit readout or the supporting-plane region](problems/cqc-2x3/lean/Sector.md), for [the two regions](problems/cqc-2x3/lean/Regions.md) $z\le1/5$ and $z\ge1999/2000$, and on [1,049 closed rectangles](problems/cqc-2x3/lean/Current.md). The [purity theorem](problems/cqc-2x3/lean/certificates/current/CQC/CurrentRelease.lean) proves $G\ge10^{-10}I_Q I_R$ in bits for every pair of bases if $\operatorname{Tr}(\rho_A^2)\le6721/10000$. The [eight-page proof](problems/cqc-2x3/paper/coverage.pdf) uses 697 rectangles to reach the closed endpoint. The first omitted corner by distance is $(0.29,0.51)$ at address 475. The [fourteen maximal bias tests](problems/cqc-2x3/lean/Horizon.md) require 959 distinct rectangles in total. [Figures and worked example](problems/cqc-2x3/paper/arxiv/coverage.tar.gz) · [Earlier 734](problems/cqc-2x3/lean/Reach.md) · [Selection theorem](problems/cqc-2x3/paper/selection.pdf)

The proofs cover [zero eigenvalues and empty columns](problems/cqc-2x3/lean/Support.md). Lean verifies [all 77 comparisons](problems/cqc-2x3/lean/FixedComparisons.md) and the [discrete tests](problems/cqc-2x3/lean/RectangleChecks.md), including 33,504 signed moment matrices.

**What remains.** The [unrestricted Lean theorem](problems/cqc-2x3/lean/certificates/CQC/GlobalRelease.lean) assumes that [one finite test](problems/cqc-2x3/lean/Table.md) succeeds. Independent integer calculations passed all [100,944 matrix controls](problems/cqc-2x3/lean/MatrixArchive.md) and [3,226 disk directions](problems/cqc-2x3/lean/DiskArchive.md). The [C++ replay](problems/cqc-2x3/checks/cover/replay-tables/README.md) passed all 1,753 rows. The [combined kernel run](https://github.com/nazeeh111/open-physics/actions/runs/53228619986/job/164836116808) joins 1,049 rows, with 499 bounded rows, 69 tail rows and all 481 of the U family. Its [residual equivalence](problems/cqc-2x3/lean/certificates/current/CQC/CurrentRows.lean) leaves 704 rows in the original table. The [shorter implication](problems/cqc-2x3/lean/Budget.md) needs the other 702 after omitting 927 and 1263. These counts refer to the published selection. [Proof map and replay commands](problems/cqc-2x3/lean/Cover.md)

**Holding both tables fixed.** The [two-signal theorem](problems/cqc-2x3/lean/Preparation.md) gives the full interval of compatible gaps when the qutrit labels are fixed as the first vectors of Bob's two bases. A [single Lean theorem](problems/cqc-2x3/lean/certificates/CQC/SignalPair.lean) verifies two rank-two states with identical tables and a gap difference strictly between 0.279225257 and 0.279225258 bit.

**Two tables, different states.** The [fixed-data paper](problems/cqc-2x3/paper/verification.pdf) determines the gap interval for two signals with fixed nonorthogonal labels. Two rank-two states with identical tables differ by more than 0.279225257 bit in quantum mutual information. [Figures and exact checks](problems/cqc-2x3/checks/preparation/README.md) · [Lean theorems](problems/cqc-2x3/lean/Preparation.md) · [Source](problems/cqc-2x3/paper/arxiv/verification.tar.gz) · [One state in two bases](problems/cqc-2x3/lean/Band.md)

#### Earlier results on P2

**The more biased readout.** With outcome scores $\pm1$ let $x\le z$ be the absolute qubit means. The [illustrated paper](problems/cqc-2x3/paper/readout.pdf) gives the sharp information bound at fixed means and the largest ratio $I_Z/[z^2(1-x^2)]$ at each positive squared radius $s=x^2+z^2$. [Lean 4](problems/cqc-2x3/lean/Readout.md) constructs an attaining density matrix for each fixed choice of qubit–qutrit bases with Alice's pair mutually unbiased. The maximizing direction switches near $s=0.999489$. The complementary correlation gap in bits is at least $3.64\cdot10^{-14}I_XI_Z$ globally and at least $10^{-10}I_XI_Z$ for $s<0.851$. These two applications use the original finite table in Lean. The maximizing direction and the strict changeover are analyzed in the paper.

**Qubit measurements.** The [sharp contraction paper](problems/cqc-2x3/paper/measurement.pdf) gives the best uniform coefficient $2d/(1+d)$ for measured relative entropy and for the fraction of Holevo information recovered. [Lean 4](problems/cqc-2x3/lean/POVM.md) proves optimality at every $d$ with arbitrary finite alphabets and complex qubit matrices. The paper characterizes the extremal measurements and gives a sharp qubit–qutrit application under a common block condition on the conditional states. Those further results have analytic proofs. The original unrestricted Lean proof still needs its separate finite computation.

**Two informative measurements.** The [three-column paper](problems/cqc-2x3/paper/columns.pdf) proves $a^2 b^2\le1200^2(g+r)$ on the closed square of qubit means with magnitudes at most $1/5$. Here $a^2,b^2$ measure the variation of the two conditional means, $g$ is the gap in nats and $r=z^2a^2+x^2b^2$. This [discharges the central hypothesis in Lean](problems/cqc-2x3/lean/Columns.md). The product bound in bits is unconditional on that entire square. Beyond the square, the unrestricted proof in Lean still requires the [remaining finite calculation](problems/cqc-2x3/lean/Table.md). The sharp constants $\sqrt6$ and $2$ when the first observable commutes with the weight matrix are proved separately in the paper.

**Near equality.** The [stability paper](problems/cqc-2x3/paper/rigidity.pdf) bounds distance to the equality states by $10^5 G_2^{1/4}$ in the full trace norm and proves that the exponent is optimal. The global estimate uses the earlier computer-assisted bound. A separate analytic argument gives the sharp coefficient $1/24$ for aligned marginals. The [formal development](problems/cqc-2x3/lean/Rigidity.md) checks the six-cycle estimate, the loss bounds on the small square and product estimates on several closed regions.

**The range at fixed data.** The [illustrated paper](problems/cqc-2x3/paper/fiber.pdf) constructs states of every rank that reproduce both observed tables exactly. If each cell lies within $10^{-4}$ of $1/6$, every rank from two to six realizes the entire gap interval $[0.0002,1.96]$ bits. The [Lean interpolation theorem](problems/cqc-2x3/lean/Fiber.md) takes two verified endpoints as hypotheses. The paper supplies the endpoint construction.

**Separate estimates.** A [stability bound](problems/cqc-2x3/paper/axis.pdf) quantifies the loss at a fair readout. The [three-pair paper](problems/cqc-2x3/paper/trine.pdf) gives the minimum gap at fixed total coherence in its family. The [projective inequality in Lean](problems/cqc-2x3/lean/Trine.md) starts with the entries of the density operator and needs no finite table hypothesis.

**Partial results, 16 December 2026.** The [preprint](problems/cqc-2x3/paper/complementary.pdf) proves that the excess is strictly below $1/200$ bit for every state, with zero eigenvalues allowed. The zero bound follows if either qutrit measurement has uniform probabilities, if any qutrit outcome has probability at least $7/10$, or if each table has at most two distinct conditional qubit means. These are sufficient conditions. If a violation exists, every state attaining the maximum excess has rank six and all twelve joint probabilities positive. That [approach](problems/cqc-2x3/ROUTES.md) left open the sign at the remaining full-rank stationary states. The project includes [exact calculations](problems/cqc-2x3/checks/README.md) and a [partial Lean 4 formalization](problems/cqc-2x3/lean/README.md).

**Further partial results, 17 December 2026.** [Sharp information exclusion for two qutrit bases](problems/cqc-2x3/paper/exclusion.pdf) gives the optimal weighted sum of the two measured informations about a common label, relative to its Holevo information. Applying it to each qubit setting bounds any excess by about $0.0810911$ times the smaller of the two matched mutual informations. It also gives two necessary comparisons with the crossed measurements. [Source archive](problems/cqc-2x3/paper/arxiv/exclusion.tar.gz) · [Integer checks](problems/cqc-2x3/checks/exclusion/README.md)

[Hellinger distance and an entropy remainder for two qutrit measurements](problems/cqc-2x3/paper/roots.pdf) gives the sharp weighted contractions for squared Hellinger and angular distances and a commutator correction for relative entropy. It proves two additional tests for a nonnegative gap, including a variance test valid with zero eigenvalues. [Source archive](problems/cqc-2x3/paper/arxiv/roots.tar.gz) · [Integer checks](problems/cqc-2x3/checks/roots/README.md) · [Lean coverage](problems/cqc-2x3/lean/Roots.md)

[Complementary correlations with small conditional signals](problems/cqc-2x3/paper/signals.pdf) proves the sign from the two tables when the two qubit means and their changes on conditioning have magnitude at most $1/10$. With arbitrary qubit means the sign holds when every change has magnitude at most $10^{-14}$, or when each change is at most $10^{-6}$ times the corresponding binary variance in magnitude. The paper proves a fourth-order qutrit inequality with sharp coefficient $1/9$. [Source and certificates](problems/cqc-2x3/paper/arxiv/signals.tar.gz) · [Exact checks](problems/cqc-2x3/checks/signals/README.md)

[A bias threshold for qubit–qutrit complementary correlations](problems/cqc-2x3/paper/biases.pdf) proves that the measured sum is at most $39999/40000$ times the quantum mutual information if the absolute qubit means sum to at least $6/5$. The statement covers all ranks and allows arbitrary conditional means. The revision bounds any excess strictly below $1/300$ bit for all states. Two incompatible conditional laws show why the estimate using only their common mean leaves a gap. [Source archive](problems/cqc-2x3/paper/arxiv/biases.tar.gz) · [Exact checks](problems/cqc-2x3/checks/biases/README.md) · [Lean coverage](problems/cqc-2x3/lean/Biases.md)

[Complementary correlations near two fair qubit readouts](problems/cqc-2x3/paper/central.pdf) proves the sign for $|x|,|z|\le1/10$, where $x,z$ are the two signed qubit means. The proof allows all conditional means and every rank. A violation would require at least one of the two binary probabilities of $+1$ to lie outside $[9/20,11/20]$. [Source archive](problems/cqc-2x3/paper/arxiv/central.tar.gz) · [Exact checks](problems/cqc-2x3/checks/central/README.md) · [Lean coverage](problems/cqc-2x3/lean/Central.md)

**Further partial result, 19 December 2026.** [Mixed moments for qubit–qutrit complementary correlations](problems/cqc-2x3/paper/moments.pdf) proves the sign for $|x|,|z|\le1/5$ at every rank. The gap is at least $(z^2\operatorname{Var}(\mathbb E[X\mid R])+x^2\operatorname{Var}(\mathbb E[Z\mid Q]))/(4000\ln 2)$ bits. If a violation exists, the larger absolute mean must exceed $1/5$ and their sum must be less than $6/5$. [Source and certificates](problems/cqc-2x3/paper/arxiv/moments.tar.gz) · [Exact checks](problems/cqc-2x3/checks/moments/README.md) · [Lean coverage](problems/cqc-2x3/lean/Moments.md)

**Qutrit marginal tests, 19 December 2026.** [Complementary correlations from the qutrit marginal](problems/cqc-2x3/paper/marginal.pdf) proves the sign when $\operatorname{Tr}\rho_B^2\le27/80$ or when every qutrit probability lies within $1/75$ of $1/3$. Theorem 1.1 also gives broader variance and covariance tests. With two biased qubit readouts, only products attain equality in these regions. [Source bundle](problems/cqc-2x3/paper/arxiv/marginal.tar.gz) · [Exact checks](problems/cqc-2x3/checks/marginal/README.md) · [Lean coverage](problems/cqc-2x3/lean/Marginal.md)

**One nearly uniform readout, 19 December 2026.** [Complementary correlations near one uniform qutrit readout](problems/cqc-2x3/paper/balance.pdf) proves the bound if the three probabilities in either qutrit measurement are within $10^{-6}$ of $1/3$, regardless of the other distribution. It also proves a comparison of the variances of one conditional qubit mean for the two qutrit measurements. Both tests apply to states of every rank. [Source](problems/cqc-2x3/paper/arxiv/balance.tar.gz) · [Exact calculations](problems/cqc-2x3/checks/balance/README.md) · [Lean 4 coverage](problems/cqc-2x3/lean/Uniform.md)

**Additional measurement pairs, 19 December 2026.** [Weighted information inequalities for qubit ensembles and complementary correlations](problems/cqc-2x3/paper/hidden.pdf) bounds any excess by $381/11242$ times the measured sum $M$. The sign holds if the sum for the crossed settings is at least $29M/40$ or if the third Pauli axis paired with both qutrit settings yields at least $2M/25$. The article also proves a sharp comparison of two gains in Holevo information on the closed qubit ball. [Source bundle](problems/cqc-2x3/paper/arxiv/hidden.tar.gz) · [Exact controls](problems/cqc-2x3/checks/hidden/README.md) · [Lean coverage](problems/cqc-2x3/lean/Hidden.md)

**Separated eigenvalues, 20 December 2026.** [Complementary correlations for separated qutrit eigenvalues](problems/cqc-2x3/paper/separation.pdf) proves the sign for all joint ranks if the ordered eigenvalues $s\ge t\ge u$ of the qutrit marginal satisfy $3s\ge7t$ and $t\ge10^6u$. In particular, at qutrit rank two the condition is $s\ge7/10$. A separate criterion applies when any qutrit outcome has probability at most $t/10^6$. The proof gives a lower bound in terms of two conditional variances. An example at $s=0.6985$ limits the method. [Source](problems/cqc-2x3/paper/arxiv/separation.tar.gz) · [Exact checks](problems/cqc-2x3/checks/separation/README.md) · [Lean 4](problems/cqc-2x3/lean/Separation.md)

**One qutrit basis free, 20 December 2026.** [Complex squares and information loss in two qutrit bases](problems/cqc-2x3/paper/square.pdf) proves sharp bounds at weight ratios $1:1$, $5:2$ and $2:5$ for the diagonals of a complex matrix square of trace zero. The resulting correction to the information bound works at all ranks. The two mixed examples have positive gaps uniformly over every qutrit basis complementary to the retained one. The final control limits the sign test. [Source](problems/cqc-2x3/paper/arxiv/square.tar.gz) · [Checks](problems/cqc-2x3/checks/square/README.md) · [Lean coverage](problems/cqc-2x3/lean/Square.md)

**Every qutrit plane, 20 December 2026.** [Complementary correlations on every qutrit plane](problems/cqc-2x3/paper/twin.pdf) proves the sign for all qutrit marginals of rank at most two and extends it to $2^{1000}\lambda_3\le\lambda_2$ in decreasing order. Under the spectral hypothesis and with both qubit means nonzero, equality holds precisely at products. A separate direct sum test allows arbitrary block weights. [Source](problems/cqc-2x3/paper/arxiv/twin.tar.gz) · [Checks](problems/cqc-2x3/checks/twin/README.md) · [Lean coverage](problems/cqc-2x3/lean/Twin.md)

**Three tests on qubit means, 20 December 2026.** [Odd trial functions for complementary correlations on a qubit and a qutrit](problems/cqc-2x3/paper/odd.pdf) gives quantitative lower bounds at every rank. Let $x,z$ be the absolute means with binary labels $\pm1$. The sign holds if $\max(x,z)\le1/4$, if $0.478\le(x+z)/2\le0.481$ and $|x-z|\le0.05$, or if $\max(x,z)\ge0.9995$. These statements allow every perpendicular Bloch coordinate and every qutrit marginal. With $xz>0$ only products give equality in these regions. [Source and data](problems/cqc-2x3/paper/arxiv/odd.tar.gz) · [Exact checks](problems/cqc-2x3/checks/odd/README.md) · [Lean coverage](problems/cqc-2x3/lean/Odd.md)

**A band of qubit marginals, 20 December 2026.** [A fourth-power trace bound for qubit–qutrit complementary correlations](problems/cqc-2x3/paper/rotation.pdf) treats arbitrary joint ranks and qutrit marginals. Write $x,z$ for the absolute Pauli means. Assume $0.400\le(x+z)/2\le0.455$, $|x-z|\le0.005$ and a perpendicular Bloch coordinate of magnitude at most $0.002$. The gap in bits is at least the sum of the two conditional-mean variances divided by $500000\ln 2$. The revision joins two previously proved squares, where the stronger denominator $100000\ln 2$ still applies. The band contains the pair of means at which the earlier relaxation to separate laws fails. [Source](problems/cqc-2x3/paper/arxiv/rotation.tar.gz) · [Exact checks](problems/cqc-2x3/checks/rotation/README.md) · [Lean 4](problems/cqc-2x3/lean/Rotation.md)

**Mixing a plane and a line, 20 December 2026.** [Mutual information under binary mixing and complementary measurements on a qutrit](problems/cqc-2x3/paper/flag.pdf) proves a sharp logarithmic bound when a bipartite state is mixed with a product. For any fixed bases, a set of line orientations of normalized Haar measure greater than $0.80167$ works for every state block diagonal in the corresponding splitting. Theorem 5.2 quantifies the remaining orientations for the test as the plane weight tends to zero. Proposition 6.1 gives a lower bound with nonzero coherence. [Source](problems/cqc-2x3/paper/arxiv/flag.tar.gz) · [Checks](problems/cqc-2x3/checks/flag/README.md) · [Lean coverage](problems/cqc-2x3/lean/Flag.md)

**Joint spectrum, 20 December 2026.** [A joint spectral bound for complementary correlations on a qubit and a qutrit](problems/cqc-2x3/paper/tail.pdf) bounds the sum of the measured mutual informations plus $S(AB)-S(A)$ by a function of the mass outside the top two joint eigenvalues. At joint rank at most two the best constant lies strictly between $1.3692666670$ and $1.370$ bits. The paper gives the first variation of the optimum and strict gap criteria at all ranks. [Source](problems/cqc-2x3/paper/arxiv/tail.tar.gz) · [Checks](problems/cqc-2x3/checks/tail/README.md) · [Lean coverage](problems/cqc-2x3/lean/Tail.md)

**Purification estimates, 20 December 2026.** [Complementary correlations near a pure marginal](problems/cqc-2x3/paper/lift.pdf) treats arbitrary finite measurements on Bob. Let $q$ be Alice’s smaller eigenvalue, $d$ the mass outside Bob’s largest eigenvalue and $e$ the mass outside the largest two joint eigenvalues. The gap in bits is at least $(d-e)\log_2^+(q/d)-d\log_2 6$ for $d>0$. The leading coefficient is sharp on a qubit and a qutrit. Table 1 gives five sufficient conditions for strict positivity. Corollary 8.1 combines this with earlier bounds. [Source](problems/cqc-2x3/paper/arxiv/lift.tar.gz) · [Checks](problems/cqc-2x3/checks/lift/README.md) · [Lean coverage](problems/cqc-2x3/lean/Lift.md)

**Prior work.** [Zhang and Qian, version 4](https://arxiv.org/html/2608.14806v4) prove the bound for a uniform qubit readout and give a strict estimate for a particular two-record family. [mxym/math PR 48](https://github.com/mxym/math/pull/48) covers states classical on either subsystem in an arbitrary local basis. The [scope review](problems/cqc-2x3/PRIOR.md) distinguishes these results from the general mixed-state question.

**Sources:** [Original CQC paper](https://arxiv.org/abs/1404.6496); [later discussion, Section 11](https://arxiv.org/html/2608.14806v2#S11); [Open Quantum Problems PN5](https://openquantumproblems.com/np/PN5).

<a id="p3"></a>

### P3. Sharp locality dependence of quantum charging power

**Result folder:** [`problems/battery-locality`](problems/battery-locality/README.md).

**Related initial-state question.** The [entanglement manuscript](problems/battery-entanglement/README.md) studies ground starts under a direct static drive. It gives the attainable matching cost at every peak fraction and the optimal order at a fixed initial budget for two-energy chargers and for general chargers in bounded time. The optimal product-start waiting time for full average-power scaling at a given locality remains open.

**Status, 15 December 2026.** [Theorem 1.1](problems/battery-locality/paper/locality.pdf#page=2) proves $F(k)=\Theta(\sqrt{k})$. The preprint gives $F(1)=2$ and $\max\{2,\sqrt{k+1}\}\le F(k)\le\min\{2(k-1+1/k),30720\sqrt k\}$ for $k\ge2$. Mathew gave the matching order from below. Wang proved restricted square-root results and the sharper linear estimate. The unrestricted upper bound here uses an expansion of the battery exponential and an analytic compression. [Lean 4](problems/battery-locality/lean/README.md) verifies the asymptotic theorem for the supremum and the exact one-site value. The best coefficient is open. [Prior work](problems/battery-locality/PRIOR.md) · [Checks](problems/battery-locality/README.md#reproduce-the-checks).

**Question.** Determine the asymptotically sharp growth of

```math
F(k)=\sup\frac{\|[H_B,H_C]\|}
{k_C^{\mathrm{eff}}\,g_B\,\|H_C\|}
```

in the cited finite-qubit battery model.

**Exact instance class.** For any finite number of battery qubits,

```math
H_B=\sum_Xh_X,\quad |X|\le k,\quad
g_B=\max_i\sum_{X\ni i}\|h_X\|.
```

The battery terms are Hermitian. Extend $H_B$ by the identity on arbitrary finite-dimensional auxiliaries. Write $H_C=\sum_Yc_Y$ with Hermitian charging terms, where a term may involve both battery and auxiliary degrees of freedom; $k_C^{\mathrm{eff}}$ is the maximum number of battery sites touched by one charging term. Both interaction decompositions belong to the instance. The supremum ranges over all admissible finite sizes and nonzero denominators. Every norm is the operator norm.

**Original criterion.** The supplied plan carries forward an $\Omega(\sqrt{k})$ construction and an $O(k)$ universal upper bound. Closing the gap requires a universal upper bound and a matching family establishing the sharp asymptotic order; it need not be a pure power. Replacing $\|H_C\|$ by $\sum_Y\|c_Y\|$ changes the problem. Improving only one bound is partial. The commutator-norm question is distinct from attainability under a ground-state or other initial-state restriction.

**Sources:** [Mathew, specified model](https://arxiv.org/html/2609.06104v1); [Open Quantum Problems PO4](https://openquantumproblems.com/np/PO4); [related later work](https://arxiv.org/abs/2610.28614).

<a id="p4"></a>

### P4. Universal saddle-center birth of cycler families

**Result folder:** `problems/cycler-family-birth`.

**Question.** Does every existing symmetric $(k_1,k_2)$ ballistic prograde cycler family in the planar circular restricted three-body problem arise at its maximal Jacobi constant through a saddle-center bifurcation of the return map, as conjectured by Ross–Roberts-Tsoukkas?

**Exact dynamical model.** The primary masses are $1-\mu$ and $\mu$ at $(-\mu,0)$ and $(1-\mu,0)$, with $0<\mu\le1/2$. With $r_i$ the distance to primary $i$,

```math
\Omega=\frac{x^2+y^2}{2}+\frac{1-\mu}{r_1}+\frac{\mu}{r_2},\qquad
\ddot x-2\dot y=\Omega_x,\quad
\ddot y+2\dot x=\Omega_y,\qquad
C=2\Omega-\dot x^2-\dot y^2.
```

The reversible symmetry is $(x,y,\dot x,\dot y,t)\mapsto(x,-y,-\dot x,\dot y,-t)$. The source's temporary-capture definition, section crossings and counts $k_1,k_2\ge1$ define the family class. Family identity and maximal continuation must be stated consistently with that source; endpoint existence and nondegeneracy are conclusions to establish, not extra assumptions.

**Resolution.** A universal theorem or a rigorously certified exceptional family settles the conjecture. A generic fold theorem alone does not show that every family satisfies its hypotheses. Exceptional mass ratios, collisions, escape and other endpoint behavior must be covered where relevant to the claimed scope. A finite parameter scan or fold in a projection does not prove a global maximum or universal birth.

**Baseline and evidence.** The published Earth–Moon $(3,3)$ orbit is the first comparison case; its initial state needs refinement before interpreting return-map or stability quantities. A rigorous family result on a nontrivial restricted domain is partial. Numerical proof steps require replayable bounds for integration, periodicity and the asserted bifurcation/family properties. Planar linear, vertical linear and nonlinear orbital stability are distinct claims.

**Sources:** [Original cycler paper, specified version](https://arxiv.org/html/2606.29189v3); [journal record](https://doi.org/10.1103/6jy8-bls1).

<a id="p5"></a>

### P5. Subcriticality in reduced rotating convection

**Result folder:** `problems/rotating-convection-subcriticality`.

**Question.** Can global attraction to conduction fail below the first linear instability in the exact infinite-Prandtl reduced model of rapidly rotating internally heated convection studied by Zhang, Arslan, Maffei and Jackson?

**Exact model.** Use the source's admissible parameter regime, uniform heating and horizontally periodic layer. The reduced Rayleigh number is $R_r=R E^{4/3}$. The equations are

```math
\begin{aligned}
\psi_Z&=R_r\theta+\Delta_h w, &-w_Z&=\Delta_h\zeta, &\zeta&=\Delta_h\psi,\\
\theta_t+J(\psi,\theta)+w\Theta_Z&=\Delta_h\theta,\\
E^{-2/3}\Theta_t+\partial_Z\overline{w\theta}&=\Theta_{ZZ}+1.
\end{aligned}
```

Here $\Delta_h$ is the horizontal Laplacian, $J(f,g)=f_xg_y-f_yg_x$, and the overbar is horizontal averaging. The fields $w,\zeta,\psi,\theta$ have zero horizontal mean. At $Z=0,1$, impose

```math
w=\zeta_Z=\psi_Z=\theta=\Theta=0.
```

Retain $E$ and the horizontal periods $E^{-1/3}L_x,E^{-1/3}L_y$. The conduction solution is $\Theta_c=Z(1-Z)/2$, with $w=\psi=\zeta=\theta=0$.

**Exact quantifiers.** Let $R_{\mathrm{lin}}(E)$ be the first stationary or oscillatory linear-instability threshold, minimized over all nonzero horizontal wavenumbers. Does there exist an admissible $E$, a periodic domain and $0<R_r<R_{\mathrm{lin}}(E)$ for which some admissible global regular finite-energy solution fails to satisfy both $\theta\to0$ and $\Theta-\Theta_c\to0$ in $L^2$? The theorem must specify its regularity and parameter class.

**Resolution.** A rigorous nonconducting steady solution, time-periodic solution or other nonconvergent trajectory with explicit parameters gives a positive answer. Even an unstable invariant solution refutes global attraction; it does not establish a stable convective attractor. A negative answer requires global attraction for all admissible periods and parameters below the stated threshold. A restricted theorem or stronger sufficient stability bound is partial.

**Baseline and certification.** The supplied plan identifies a sufficient nonlinear bound near $R_r=5.82$ and a numerical stationary-onset minimum near $71.75$. The latter is not already a certified first temporal instability threshold: oscillatory modes must also be excluded for a subcriticality claim. A box-specific threshold can exceed the all-wavenumber minimum and cannot replace it. The mean-temperature time scale is binding. Failure of an energy inequality, transient growth or a finite-mode numerical branch is not a PDE proof. Numerical certificates must control omitted modes, discretization and rounding; an exact invariant reduction needs proof. Conclusions concern this reduced model unless separately transferred to the full fluid equations.

**Sources:** [Journal article](https://doi.org/10.1017/jfm.2026.12186); [full model, specified version](https://arxiv.org/html/2604.01380v2).

<a id="p6"></a>

### P6. Sharp bandwidth bound for inverse wave imaging

**Source links:** <https://doi.org/10.1088/2399-6528/aad16b> · <https://arxiv.org/abs/1803.05008>

```text
/goal Prove or refute Conjecture 1 of Karamehmedovic, "Explicit tight bounds on the stably recoverable information for the inverse source problem": https://doi.org/10.1088/2399-6528/aad16b (preprint https://arxiv.org/abs/1803.05008).

For all real 0<x<=z, let S_m(x,z)=(J_m(z)^2+Y_m(z)^2)*(J_m(x)^2-J_(m-1)(x)*J_(m+1)(x)), with m a nonnegative integer and J,Y the ordinary Bessel functions. Let y_(m,1) denote the first positive zero of Y_m. Determine whether S_m(x,z)>S_(m+1)(x,z) whenever x<=y_(m,1). This is the source's angular-mode singular-value bandwidth upper bound, since x=kR0, z=kR and the first positive Y zeros increase with order. Verify the equivalence and normalization against the original paper. Do not replace the near-field operator by the far-field model or restrict to equal radii.

Recheck the literature, LeftToSolve and public proof records before starting. Reproduce the source's spectrum and use Bessel recurrence identities, integral representations, order/argument inequalities and certified numerics as appropriate. A universal strict inequality or a rigorously certified admissible violation resolves the claim; numerical sampling and restricted bounds alone do not. For a counterexample, certify both the zero condition and the inequality using rigorous error bounds, including equality if claimed.

Work in nazeeh111/open-physics under problems/inverse-source-bandwidth. Independently verify the result, pursue Lean 4/mathlib with compatible Physlib definitions where useful, and report the exact formalization scope. For a resolution, write a referenced LaTeX research paper and compile its PDF. Preserve reproducible evidence, actual human/AI contributions, and any remaining gaps; update the source plan and index, commit and push, and link verified results from nazeeh111.github.io. Stop at resolution, prior resolution, budget limit or exhaustion of credible approaches; label partial work accurately.
```

<a id="p7"></a>

### P7. Full rank of quantum-walk average mixing

**Result folder:** `problems/quantum-walk-average-mixing`.

**Question.** For every finite simple primitive distance-regular graph on $n\ge3$ vertices, does the infinite-time average mixing matrix of its adjacency-driven continuous-time quantum walk have ordinary rank $n$?

**Definitions.** For adjacency matrix $A$, let $E_r$ be the orthogonal projector onto the eigenspace for its $r$-th distinct eigenvalue. With $\circ$ denoting entrywise multiplication, the Cesàro average is

```math
\overline M=\lim_{T\to\infty}\frac1T\int_0^T
e^{itA}\circ e^{-itA}\,dt=\sum_r E_r\circ E_r.
```

Primitivity requires connectivity of every distance-$i$ graph for $1\le i\le\operatorname{diam}(G)$. The size condition excludes $K_2$.

**Resolution.** A universal nonsingularity theorem or an actual graph satisfying the hypotheses with a certified nonzero kernel vector settles the question. A parameter array alone requires a proof of graph realizability.

**Sources:** [Coutinho–Guo, preprint Problem 4.1](https://arxiv.org/html/2404.02236v1) · [published Problem 4.2](https://doi.org/10.1515/spma-2024-0025).

**External proof review · 11 December 2026.** [Jaime Nistal’s 9 December note, §§1–4](https://github.com/n1stal/conjecture-lab/blob/eebcfdab4e76113bfa763c7e354c2314f2d5df1b/research/2026-12-09-quantum/distance-regular-average-mixing-rank/PROOF.md) treats the same adjacency walk and ordinary Cesàro matrix. For a connected distance-regular graph of diameter $D\ge1$ it claims $\ker\overline M=\ker(A_D+k_DI)$, where $A_D$ is the distance-$D$ adjacency matrix and $k_D$ its valency.

The note uses radial eigenvectors and their differences to identify the kernel. Its final step excludes a bipartite component of the last distance graph under the stated primitivity and $n\ge3$ assumptions. The exceptional $K_2$ lies outside P7. This covers the full target. The infinite family of rank-two examples for published Problem 4.1 concerns another question. [Catalogue A57](https://openquantumproblems.com/p/A57) reports a hand check and tests on 29 graphs. The note records Lean verification as pending. This is an external proof claim with a matching statement, pending independent proof review here.

<a id="p8"></a>

### P8. Universal qubit frustration-freeness cutoff

**Result folder:** `problems/qubit-frustration-free-cutoff`.

**Question.** Find an explicit integer $L_0\ge2$ such that, for every admissible pair of interactions, $\ker H_{L_0}\ne\{0\}$ implies $\ker H_L\ne\{0\}$ for every integer $L\ge2$.

**Exact model.** Each site of an open $L\times L$ square lattice carries a qubit. Fix two positive semidefinite Hermitian matrices $h_h,h_v\in M_4(\mathbb C)$, each with minimum eigenvalue zero. The Hamiltonian is

```math
H_L=\sum_{(u,v)\text{ horizontal}} h_h^{(u,v)}
   +\sum_{(u,v)\text{ vertical}} h_v^{(u,v)}.
```

Each edge of the indicated type carries the same translated two-site operator, with a consistent ordering of the sites. Complex entries, degeneracies and zero interactions are allowed.

**Resolution.** Give a numerical cutoff or an explicit integer expression independent of both interactions, with a proof of the implication for the entire model. A nonconstructive existence proof or an algorithm for each fixed lattice size leaves the explicit uniform bound open.

**Source:** [Shiraishi, Supplement I.3](https://arxiv.org/html/2611.07337v1).

<a id="p9"></a>

### P9. Existence of an eleven-qubit code of dimension 33 and distance at least three

**Result folder:** `problems/eleven-qubit-distance-three-code`.

**Question.** Does an unassisted complex quantum code $((11,33,3))_2$ exist?

**Exact conditions.** On $(\mathbb C^2)^{\otimes11}$ seek an orthogonal projector $P=P^\dagger=P^2$ with $\operatorname{Tr}P=33$ satisfying

```math
PEP=\frac{\operatorname{Tr}(PE)}{33}\,P
```

for every Pauli string $E\in\{I,X,Y,Z\}^{\otimes11}$ of weight one or two. These 528 conditions express exact correction of an arbitrary error on one unknown qubit. Degenerate codes and arbitrary complex subspaces are admissible.

**Resolution.** An exact construction must certify the rank and all the compression identities. Nonexistence requires excluding the entire class of projectors. Exclusions limited to stabilizer or codeword-stabilized constructions give restricted results.

**Sources:** [Quantum information and quantum computing problem record](https://qiqc-op.com/problem/op_0ace432292929e70/) · [eleven-qubit bounds, Table 1](https://arxiv.org/abs/2603.19901) · [Rigby–Olivier–Jarvis](https://arxiv.org/abs/1907.04537).

<a id="p10"></a>

### P10. Quantum capacity of the symmetric platypus channel

**Result folder:** `problems/symmetric-platypus-capacity`.

**Question.** Determine the exact unassisted quantum capacity of the channel $\mathcal N$ with input and output $A=B=\mathbb C^3$ and environment $E=\mathbb C^2$.

**Exact channel.** In $B\otimes E$ order the defining isometry is

```math
V|0\rangle=(|00\rangle+|11\rangle)/\sqrt2,\qquad
V|1\rangle=|20\rangle,\qquad V|2\rangle=|21\rangle.
```

Write $\mathcal N(\rho)=\operatorname{Tr}_E(V\rho V^\dagger)$ and $\mathcal N^c(\rho)=\operatorname{Tr}_B(V\rho V^\dagger)$. For each $m$, maximize over all density operators on $A^{\otimes m}$, using von Neumann entropy in bits with $0\log 0=0$:

```math
q_m=\max_\rho\left[S(\mathcal N^{\otimes m}(\rho))-
 S((\mathcal N^c)^{\otimes m}(\rho))\right],\qquad
Q(\mathcal N)=\sup_{m\ge1}q_m/m.
```

**Resolution.** The supplied target gives $q_1=\log_2((1+\sqrt5)/2)$ and $q_2=2q_1$. Showing $q_m\le m q_1$ for every $m$ establishes $Q(\mathcal N)=q_1$. A certified input exceeding $m q_1$ for any $m\ge3$ refutes that equality. Determining the capacity in that case requires matching achievable and converse bounds for the same channel.

**Sources:** [Quantum information and quantum computing problem record](https://qiqc-op.com/problem/op_dfb4aa012543d43a/) · [platypus channels, §§3–7](https://arxiv.org/abs/2202.08380v2).

<a id="p11"></a>

### P11. Strong Holevo additivity for qutrit-to-qubit channels

**Result folder:** `problems/qutrit-qubit-holevo-additivity`.

**Question.** For every complex-linear completely positive trace-preserving map $\Phi:M_3(\mathbb C)\to M_2(\mathbb C)$ and every such map $\Omega:M_d(\mathbb C)\to M_e(\mathbb C)$ with finite $d,e\ge1$, does $\chi(\Phi\otimes\Omega)=\chi(\Phi)+\chi(\Omega)$ hold?

**Definition.** For von Neumann entropy $S$ in bits, define

```math
\chi(\Lambda)=\sup_{\{p_i,\rho_i\}}
\left[S\!\left(\sum_i p_i\Lambda(\rho_i)\right)
-\sum_i p_i S(\Lambda(\rho_i))\right].
```

The supremum ranges over all finite ensembles of positive semidefinite trace-one inputs, with $p_i\ge0$ and $\sum_i p_i=1$. Joint inputs for the product channel may be entangled. The output dimension of $\Phi$ imposes no requirement of a two-dimensional environment.

**Resolution.** A proof must cover arbitrary Kraus ranks and all finite-dimensional partners. A counterexample can be certified by giving explicit channels and a joint ensemble whose Holevo information strictly exceeds the sum of rigorous global upper bounds for the individual Holevo quantities.

**Sources:** [Wu, Lemma 5.1, Theorem 5.2 and §6](https://arxiv.org/abs/2610.40585) · [accompanying repository](https://github.com/pxwu24/additivity-of-classical-communication) · [related environment-dimension result](https://arxiv.org/abs/2611.40180).

<a id="p12"></a>

### P12. Yang–Mills existence and mass gap

**Result folder:** `problems/yang-mills-existence-mass-gap`.

**Question.** For every compact simple gauge group $G$, establish a nontrivial pure quantum Yang–Mills theory on $\mathbb R^4$ satisfying the axioms in the Clay problem statement and exhibiting a finite positive mass threshold.

**Exact scope.** The same continuum theory must realize the Yang–Mills local observables and their specified short-distance behavior. Normalize the vacuum energy to zero. For the physical Hamiltonian $H$ in the vacuum sector, the gap condition requires a $\Delta>0$ such that

```math
\operatorname{spec}(H)\cap(0,\Delta)=\varnothing.
```

**Resolution.** Establish existence and the spectral gap together for every group in the stated class. A construction through lattice or finite-volume approximations must establish the axioms in the limiting theory and retain a positive gap for its full physical spectrum in fixed physical units.

**Source:** [Jaffe–Witten, Clay Mathematics Institute problem statement](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf).

**31 December 2026.** [Ordered conditional correlations](problems/yang-mills-existence-mass-gap/transfer/output/pdf/angles.pdf) gives the sharp finite-list bound and a conditional three-strip route to a physical gap. The [spectral test](problems/yang-mills-existence-mass-gap/transfer/formal/README.md) has a Lean 4 formalization. A [strong-coupling band calculation](problems/yang-mills-existence-mass-gap/transfer/output/pdf/band.pdf) keeps the spatial lattice fixed. [The continuum challenge](problems/yang-mills-existence-mass-gap/transfer/CHALLENGES.md) remains open for the interacting field.

**20 December 2026.** [One stress three-point function and the full vacuum threshold](problems/yang-mills-existence-mass-gap/paper/one-triple.pdf) proves a conditional rate criterion for a single phase or a common gap over the matched phase space. In disjoint momentum windows the required excess is $\Lambda>K_g+K_h$. Without spatial filters, (6.5) requires $\Lambda_0>0$ from a scheduled triple and reference pair. The local translation law must act on a total family. The [remaining estimate](problems/yang-mills-existence-mass-gap/audit/paused.md) is unproved for the specified four-dimensional Wilson family after mesh removal and the volume limit. The [review record](problems/yang-mills-existence-mass-gap/audit/reviews/one-triple-disposition.md) addresses orientations, phase averaging and proof scope.

**December 20, 2026 UTC.** [Null pairs](problems/yang-mills-existence-mass-gap/paper/null-pairs.pdf) gives a conditional test at any one strictly spacelike difference using the closed support of excited transitions. For one nonnegative compact filter $f$ in $|\mathbf k|>k^0>0$, prove $\limsup_p(-\log W_p(f))/P_p>\inf_{f(k)>0}(|\mathbf k|-k^0)/2$ for the normalized periodic law after mesh removal. The right side is positive even without a gap. [Time samples](problems/yang-mills-existence-mass-gap/paper/thermal-samples.pdf) recover a local rate at increasing resolution. [A free scalar calculation](problems/yang-mills-existence-mass-gap/paper/scalar-transfers.pdf) distinguishes the thermal, vacuum and fixed-spacing limits. A strict improvement for the specified Wilson family remains open.

**December 20, 2026 UTC.** The [ordered-field argument](problems/yang-mills-existence-mass-gap/paper/ordered-fields.pdf) uses the same vacuum attachment for the local translation charges and the measured heat operators. Under the quantitative charge hypotheses, a zero infimum of thresholds is attained in a supported phase. The [thermal transition bound](problems/yang-mills-existence-mass-gap/paper/thermal-edges.pdf) gives $0\le\alpha(g)\le m_\chi$ for the rate in the period of the normalized small-difference test. This excludes an earlier, stronger power estimate in the mesh. A positive value of $\alpha(g)$ for some physical $g>0$ remains unproved. A [finite-period comparison](problems/yang-mills-existence-mass-gap/paper/periodic-corrections.pdf) gives a different sufficient estimate on one-sided errors and examples limiting the use of bounded lag ranges.

**December 20, 2026 UTC.** [Three neighboring shifts](problems/yang-mills-existence-mass-gap/paper/adjacent-energy.pdf) recover the first and second energy forms on a graph core after the mesh and volume limits. The construction inputs give finite positive-energy excitations in every supported phase. For the specified phase $\chi$, it remains to prove $\|H_\chi f\|^2\ge g\langle f,H_\chi f\rangle$ with one physical $g>0$ for every trial. A [boundary comparison](problems/yang-mills-existence-mass-gap/paper/binary-windows.pdf) gives a separate sufficient inequality. The [momentum-density test](problems/yang-mills-existence-mass-gap/paper/binary-stress.pdf), [clover calibration](problems/yang-mills-existence-mass-gap/paper/clover-section.pdf) and [spatial moments](problems/yang-mills-existence-mass-gap/paper/spatial-moments.pdf) connect a fixed binary event to the stress spectrum. Their full spectral conclusions require the stated translation and reconstruction hypotheses.

**December 20, 2026 UTC.** Under the stated net, stress and translation hypotheses, [a local entropy bound](problems/yang-mills-existence-mass-gap/paper/logarithmic-effects.pdf) gives a quantitative lower bound on light-cone spectral weight in a gapless theory. [Shrinking bounded observations](problems/yang-mills-existence-mass-gap/paper/shrinking-probes.pdf) recover the unweighted threshold of each calibrated word with the cutoff removed before volume and the long-time limit last. A [winding-current counterexample](problems/yang-mills-existence-mass-gap/paper/winding-predictions.pdf) shows why optimizing a polynomial of conditional projections can still miss the physical decay rate. The [source audit](problems/yang-mills-existence-mass-gap/audit/december-20.md) explains which construction statements are used. A strictly positive edge on a dense physical family remains open.

**December 16, 2026 UTC.** The [proof archive](problems/yang-mills-existence-mass-gap/research-index.md) records the precise scope of the analytical results, [external construction](problems/yang-mills-existence-mass-gap/audit/sources.md) and [local formal proofs](problems/yang-mills-existence-mass-gap/lean/README.md). For the vacuum and stress satisfying the [spin-two comparison](problems/yang-mills-existence-mass-gap/paper/spin-two.pdf), the full threshold $m$ and timelike spin-two edge $M_2$ satisfy $0\le m\le M_2\le 2m<\infty$. Showing $M_2>0$ for the specified Wilson limit would suffice. The [one-step prediction estimate](problems/yang-mills-existence-mass-gap/paper/temporal-gradients.pdf) gives another sufficient test requiring a strict rate above the light cone on a physical momentum band.

For an isotropic $\mathrm{SU}(q)$ Wilson transfer with one short spatial circle, [a sharp interface estimate](problems/yang-mills-existence-mass-gap/paper/sharp-interface.pdf) and [a cyclic comparison](problems/yang-mills-existence-mass-gap/paper/cyclic-interface.pdf) determine the leading logarithm of the first splitting and identify exactly $q$ low levels in the stated regime. That circle shrinks in physical units on logarithmic cutoff tuning. These energies do not decide positivity on the full vacuum complement of the four-dimensional theory. See the [limits and units](problems/yang-mills-existence-mass-gap/README.md) and [standalone repository](https://github.com/nazeeh111/yang-mills-existence-mass-gap).

**December 12, 2026 UTC.** [From the energy density to the full vacuum gap](problems/yang-mills-existence-mass-gap/paper/ward-gap.pdf) proves $m\le M\le 2m$ for the full threshold $m$ and energy-density edge $M$ under the specified translation Ward, slab and spectrum assumptions. The physical gap is equivalent to a sign test on an unbounded family of matrices in a fixed time interval. A nonzero bounded-energy excitation requires the stated nontriviality and field identification in the same phase. The application of this step to the assessed reconstruction was outside the review of this article. Strict positivity on the selected four-dimensional Wilson trajectory remains open. [Checks and remaining estimates](problems/yang-mills-existence-mass-gap/README.md).

**Research record (December 2, 2026).** [Bare holonomy separation theorem, periodic-sheet example, and physical-time test](problems/yang-mills-existence-mass-gap/README.md). Partial lattice results. The continuum existence and mass-gap target remains open.

**Follow-up.** [Conditional graph laws, physical-time blocks and the rank-one bare graph reconstruction](problems/yang-mills-existence-mass-gap/paper/thin-graph-laws.pdf). The [variance criterion](problems/yang-mills-existence-mass-gap/wall-variance.md) identifies the missing uniform estimate for the Wilson continuum trajectory.

**Further partial result.** [SU(2) action fluctuations and Wilson update filters](problems/yang-mills-existence-mass-gap/paper/sweep-spectrum.pdf). A conditional white-noise component separates from the scalar field on the refining unit torus. The physical spectrum of the remaining field and the full four-dimensional mass gap remain open.

**December 3 follow-up.** [Positive-time layer estimate](problems/yang-mills-existence-mass-gap/paper/sweep-spectrum.pdf) and [exact spectral controls](problems/yang-mills-existence-mass-gap/spectral_control.py). The uniform decay obtained from susceptibility and reflection positivity is algebraic. The physical gap remains open.

**Wilson action variance.** [Sharp lower coefficient and white-noise limit](problems/yang-mills-existence-mass-gap/paper/ward-action.pdf). The scalar action loses propagation at the stated normalization along heat-capacity saturation sequences. The full physical spectrum is open.

**Continuum trace.** [Invariant-mass bounds](problems/yang-mills-existence-mass-gap/paper/trace-spectrum.pdf) from the pinned construction and positive tensor spectral representation. The absence of a massless trace pole leaves open continuous weight near zero and the gap of the full vacuum sector.

**Full-spectrum reduction.** [Cubic averages on an open momentum band](problems/yang-mills-existence-mass-gap/paper/cubic-gap.pdf) and transfer of an exact mixed spectral exclusion to the selected phase. The required strict energy margin remains unproved.

**Physical time and Wilson updates.** The [fixed-parity propagation and bridge estimates](problems/yang-mills-existence-mass-gap/paper/cubic-gap.pdf) sharpen the sufficient decay rate and identify a conditional-variance obstruction. [SU(2) trials and reproducible data](problems/yang-mills-existence-mass-gap/sweep_test/) test individual probes on small tori. A strict bound for the physical generating probes after cutoff removal remains open.

**Local periodic test.** [Selected-phase correlation formula](problems/yang-mills-existence-mass-gap/paper/phase-threshold.pdf) reduces the full threshold to one growing-separation statistic on a matching diagonal of periodic lattices. [Physical-time measurements](problems/yang-mills-existence-mass-gap/sweep_test/physical/) check its finite-box ingredients. The required exponential Wilson estimate stays open.

**Anisotropic transfer gap.** [Temporal blocking, continuum-time gap and square-tube obstruction](problems/yang-mills-existence-mass-gap/paper/slab-transfer.pdf). The positive gap and finite-energy witness hold in an interacting model after temporal refinement and spatial volume exhaustion. Spatial continuum removal and a bound in the designated four-dimensional phase remain open.

**Weak-coupling replica test.** The [raw-swap and tree-gauge estimates](problems/yang-mills-existence-mass-gap/paper/slab-transfer.pdf) quantify why direct link exchanges cease to separate local faces as β grows. A small action cost for gauge-aligned switches at physical distances is open.

**Repeated aligned exchanges.** A [finite-volume winding observable](problems/yang-mills-existence-mass-gap/paper/slab-transfer.pdf) has subexponential relaxation for updates consisting solely of aligned residual exchanges, even though their acceptance tends to one at weak coupling. The physical Hamiltonian gap on the continuum trajectory remains open.

<a id="p13"></a>

### P13. Two-qutrit isoentangled mutually unbiased bases

**Question.** Can a complete set of measurements on two qutrits be mutually unbiased while every measurement vector has the same entanglement spectrum? Seek ten orthonormal bases of $\mathbb C^3\otimes\mathbb C^3$. Vectors $u,v$ from different bases must satisfy $\lvert\langle u,v\rangle\rvert^2=1/9$. The three eigenvalues of $\operatorname{Tr}_B(|u\rangle\langle u|)$, as an unordered list with multiplicity, must be identical across all 90 vectors.

**Scope checked 11 December 2026.** [QIQCOP, record 01b6d53b3c2b1ef9](https://qiqc-op.com/problem/op_01b6d53b3c2b1ef9/) specializes the [equal-prime question of Damski and Życzkowski, §I](https://arxiv.org/abs/2611.18232). [Czartowski et al.](https://arxiv.org/abs/1906.12291) obtain five such bases for two qubits. For two qutrits [Damski et al., §IV.2 and Theorem 2](https://arxiv.org/abs/2603.15550v2) give nine bases from local Weyl–Heisenberg operations. Completing them with the computational product basis leaves the common-spectrum requirement unmet.

**Resolution.** A construction must verify orthonormality, all cross-basis overlaps and one common spectrum exactly. Equal average entanglement or equal purity alone is insufficient. A negative answer must exclude all complete sets, including those without covariance.

<a id="p14"></a>

### P14. Seven-qubit code for one logical qutrit

**Question.** Can seven qubits store a three-level system while correcting an arbitrary error on one unknown qubit, with no assistance? An $((7,3,3))_2$ code is a three-dimensional complex subspace of $(\mathbb C^2)^{\otimes 7}$ with distance at least three. Equivalently, its encoding matrix $V\in\mathbb C^{128\times3}$ must satisfy

```math
V^\dagger V=I_3,\qquad V^\dagger E V=c_E I_3
\quad\text{for every }E\in\{I,X,Y,Z\}^{\otimes7}
\text{ of weight }1\text{ or }2.
```

Weight counts nonidentity factors. There are $7\cdot3+\binom{7}{2}3^2=210$ phase-free tests. Together with the identity condition, these tests cover all products of single-qubit errors up to phase. The scalar may depend on $E$ and need not vanish.

**Bounds checked 11 December 2026.** [Steane’s code](https://arxiv.org/abs/quant-ph/9601029) encodes two dimensions. [Anglès Munné and Huber, Table 1](https://arxiv.org/abs/2603.19901) give $2\le K_{\max}(7,3)\le3$, where $K_{\max}$ is the largest possible dimension. [Chuang et al., Corollary 3](https://arxiv.org/abs/0803.3232) exclude dimension three for codeword-stabilized codes. [Cao et al., §5.1](https://arxiv.org/abs/2204.03560v3) report an unsuccessful variational search. The [QIQCOP entry and references](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/) leave the unrestricted case undecided.

**Seven-qubit qutrit · open · 1 January 2027.** [What is proved and where the search stops](problems/seven-qubit-qutrit/HANDOFF.md) · [Measurement theorem](problems/seven-qubit-qutrit/measurements/measurements.pdf) · [Exact tests for proposed spans](problems/seven-qubit-qutrit/flags/checks/README.md)

The maximum protected dimension is two or three. Every hypothetical code must show repeated pairs of outcomes in every locally rotated stabilizer measurement. An explicit family explains why [three linear cuts](problems/seven-qubit-qutrit/flags/flags.pdf#page=4) can settle smaller spans yet fail on the full space at every degree.

<details>
<summary>Earlier seven-qubit results, papers and verification records</summary>

**Open with partial results, 28 December 2026.** The [paper](problems/seven-qubit-qutrit/paper/qutrit.pdf) excludes a singular error Gram matrix and even a single codeword in a locally rotated two-dimensional stabilizer subspace. Losing any three qubits would prevent perfect recovery. With four qubits retained, entanglement fidelity is below 0.934. With three retained it is below 0.498 for the qutrit and below 0.928 for any logical qubit inside it. Four sites still reveal at least three independent real parameters, six under purity. On any five sites, any two of the weights three, four and five suffice for state tomography with repeated preparations and a known encoder. Weight four alone gives tomography on at least 14 of the 21 possible five-site sets, at least 15 under purity. No product of six or seven Pauli axes can act by a common phase. A nontrivial product unitary acting by a common phase would be a five-site parity in suitable bases. Each of the 16 allowed bit strings would have strictly positive probability and would leave a scaled isometry to the remaining two qubits. Removing any one Pauli test gives a sharp maximum dimension of four. At every qubit the spin-reversed weight-two pairings would span all alternating forms on the logical space. At least 11 of the 21 pairs would contribute, or at least 17 in a pure code. The 21 cubics formed by applying single-site errors with spin-pairing coefficients span at least 15 complex dimensions, at least 16 in the pure case. Under purity the separate family of pair contractions spans at least three dimensions orthogonal to the error images. At least 34 of the 35 four-site sets would have a nonscalar Pauli compression of exact weight four, even without purity. On any exceptional set the spin-averaged marginal has rank eight to twelve and unequal nonzero eigenvalues. No triple could realize a nontrivial sharp logical measurement by local operations and classical communication. In a pure code joint measurements on a triple are excluded as well. Every codeword must have Schmidt rank at least seven on some three-versus-four cut. The full encoding tensor must reach rank thirteen on at least two cuts. Two rational moment constructions rule out sum-of-squares refutations through degree eight in the original amplitudes, even in a pure variant with additional spin and cubic constraints. The physical symmetry group made of qubit permutations and local unitaries would be finite and solvable modulo phase. Its order could have no prime divisors other than 2 and 3. The permutation image has order dividing 144. The proof covers 16 seven-cycle spectra and 58 five-cycle spectra, allowing independent rotations even on fixed qubits. The pure case and the case of nonzero low-weight expectations both remain unresolved. See [proofs and certificates](problems/seven-qubit-qutrit/README.md), [formal coverage](problems/seven-qubit-qutrit/lean/README.md) and [prior work](problems/seven-qubit-qutrit/PRIOR.md).

The [companion paper](problems/seven-qubit-qutrit/leakage/proximity.pdf) proves $62\delta+77\varepsilon>1$ for any specified joint outcome of two independent commuting Pauli checks. Here $\delta$ is the probability of missing the outcome on a maximally mixed logical input and $\varepsilon$ is the largest Frobenius norm of a traceless compression in the 210 tests divided by $\sqrt3$. The tests use the same local frame as the checks. At zero error every stabilizer subspace of dimension at most 32 has average mass below $61/62$ even after local rotations. The [proof data](problems/seven-qubit-qutrit/leakage/README.md) cover all seven exceptional types of Zhang and Cui. An unrestricted subspace could still satisfy these bounds.

The [error-span paper](problems/seven-qubit-qutrit/extension/extension.pdf) proves that the identity and the 210 Pauli errors would generate at least 124 dimensions from the three codewords. They generate all 128 if the sum of squared low-weight means of the normalized projector is at most $17/2500$. For every four-dimensional solution of 209 tests, every three-plane in it has a nonscalar compression of the omitted test. Its operator-norm distance to the scalars exceeds $651/1000$ for a missing single and equals one for a missing pair. The [source archive](problems/seven-qubit-qutrit/extension/arxiv/extension.tar.gz) includes the integer certificates. The [Lean modules](problems/seven-qubit-qutrit/lean/README.md) prove the separate analytic bound and implications of the energy estimates.

The [paper on single-error spectra and local symmetries](problems/seven-qubit-qutrit/axes/axes.pdf) bounds all 22 eigenvalues of the single-error Gram matrix strictly between $0.1$ and $1.87$. At least 124 eigenvalues of the sum of the 211 image projectors exceed $4\cdot 10^{-8}$. A physically nonscalar product of one-qubit gates acting as a scalar on the code would require the sum of squared one- and two-site means to exceed $3\cdot 10^{-11}$. In particular it is excluded for a pure code. Neither purity nor the existence of such a product is required in the problem. [Source archive](problems/seven-qubit-qutrit/axes/arxiv/axes.tar.gz) · [Independent checks](problems/seven-qubit-qutrit/axes/README.md)

The [transversal group paper](problems/seven-qubit-qutrit/orders/orders.pdf) treats every product of one-qubit gates preserving the code. In a common set of local bases these products would be commuting Pauli words up to phase. There would be at most eight physical classes and at most four distinct logical actions modulo phase. The exclusions apply to arbitrary complex subspaces. A solution could have no nontrivial product symmetry. [Source archive](problems/seven-qubit-qutrit/orders/arxiv/orders.tar.gz) · [Independent checks](problems/seven-qubit-qutrit/orders/README.md)

The [paper on individual codewords](problems/seven-qubit-qutrit/support/support.pdf) shows that every nonzero word would have at least 11 nonzero entries in every product of local orthonormal bases. The bound rises to 16 when the 210 Pauli means vanish. The proof allows arbitrary complex amplitudes. It leaves open whether a code with more widely supported words exists. [Source archive](problems/seven-qubit-qutrit/support/arxiv/support.tar.gz) · [Independent checks](problems/seven-qubit-qutrit/support/README.md)

The [Hamming distance paper](problems/seven-qubit-qutrit/separation/separation.pdf) gives a sharp bound of two protected dimensions if even one nonzero word has support of classical minimum distance at least three in some product of local orthonormal bases. The result allows arbitrary complex amplitudes and singular Gram matrices. The support hypothesis has not been established for an arbitrary code. [Source archive](problems/seven-qubit-qutrit/separation/arxiv/separation.tar.gz) · [Independent checks](problems/seven-qubit-qutrit/separation/README.md)

The [product probability paper](problems/seven-qubit-qutrit/probability/probability.pdf) bounds the probability of any product outcome on any input by $p<0.167729$. A pure qutrit code would satisfy $p<1/8-10^{-9}$. Two planes forced by the weight-five and weight-six amplitudes would give four eigenvalues incompatible with an integer bound on the trace of the fourth power. The unrestricted existence question remains open. [Source archive](problems/seven-qubit-qutrit/probability/arxiv/probability.tar.gz) · [Independent checks](problems/seven-qubit-qutrit/probability/README.md)

The [measurement support and stabilizer nullity paper](problems/seven-qubit-qutrit/sparse/sparse.pdf) proves that in a pure code every nonzero input would have at least 19 possible outcomes in any product basis. In a pure code, no single encoded state can be fixed by five independent Pauli checks, even after arbitrary local rotations. The proof checks whether two more independent codewords can accompany the first state. Existence with larger supports or nonzero low-weight expectations remains open. [Source archive](problems/seven-qubit-qutrit/sparse/arxiv/sparse.tar.gz) · [Plain-language guide](problems/seven-qubit-qutrit/sparse/README.md)

The [five-check paper](problems/seven-qubit-qutrit/nullity/nullity.pdf) removes the purity assumption for stabilizer nullity. On any one encoded state, **at most four independent Pauli checks** could have certain answers, even after arbitrary local rotations. This leaves open whether a code in which every state meets that limit exists. [Source and checks](problems/seven-qubit-qutrit/nullity/arxiv/nullity.tar.gz) · [Plain-language guide](problems/seven-qubit-qutrit/nullity/README.md)

The [paper on stabilizer measurements](problems/seven-qubit-qutrit/outcomes/outcomes.pdf) proves that every nonzero word of a **pure** code would have at least five possible outcomes in every complete stabilizer measurement, even with separate rotations of the seven qubits. For general codes the bound is four. Both existence questions remain open. [Illustrated guide](problems/seven-qubit-qutrit/outcomes/README.md) · [Source and exact checks](problems/seven-qubit-qutrit/outcomes/arxiv/outcomes.tar.gz)

The [paper on pair correlations](problems/seven-qubit-qutrit/correlations/correlations.pdf) gives a necessary condition for arbitrary complex codes. If the 21 one-qubit Pauli averages have sum of squares $A_1$, the 189 two-qubit averages must have Euclidean norm at least $(10000/3333)A_1$. Consequently, if all pair marginals are products, they must all be maximally mixed. Existence remains open. [Reading guide](problems/seven-qubit-qutrit/correlations/README.md) · [Source and exact checks](problems/seven-qubit-qutrit/correlations/arxiv/correlations.tar.gz)

The [pair-marginal theorem](problems/seven-qubit-qutrit/marginals/marginals.pdf) shows that the 21 measured pairs would be compatible with a distribution positive on all 128 strings, for every choice of local bases. No individual codeword could minimize a nonconstant sum of commuting one- and two-qubit terms. The full existence question remains open. [Reading guide](problems/seven-qubit-qutrit/marginals/README.md) · [Source and exact checks](problems/seven-qubit-qutrit/marginals/arxiv/marginals.tar.gz)

The [pair spectrum](problems/seven-qubit-qutrit/spectrum/spectrum.pdf) bounds how many directions can be missed by a proposed code, its spin reversal and their two-site Pauli images. At least 126 of 128 dimensions must be reached. No nonzero missing vector can factor across a three-versus-four split or satisfy four independent Pauli checks. Existence remains open. [Reading guide](problems/seven-qubit-qutrit/spectrum/README.md) · [Source and exact checks](problems/seven-qubit-qutrit/spectrum/arxiv/spectrum.tar.gz)

[Completing a codeword in the span of the Steane family](problems/seven-qubit-qutrit/fano/fano.pdf) classifies which words in a four-dimensional complex space can be paired with a second protected state. A qutrit code could share no nonzero word with that span, even after arbitrary invertible changes on individual qubits. The general question remains open. [Illustrated guide](problems/seven-qubit-qutrit/fano/README.md) · [Test a new family](problems/seven-qubit-qutrit/fano/checks/README.md) · [Source and exact checks](problems/seven-qubit-qutrit/fano/arxiv/fano.tar.gz)

[Small spans of local errors and a seven-qubit obstruction](problems/seven-qubit-qutrit/reach/reach.pdf) characterizes the W state by a minimum at one error weight and classifies five-qubit states close to that minimum. In the seven-qubit problem, any direction missed by the code, its spin reversal and their weight-two error images must be entangled across all 21 two-versus-five splits. Existence remains open. [Illustrated guide](problems/seven-qubit-qutrit/reach/README.md) · [Exact classifier](problems/seven-qubit-qutrit/reach/checks/README.md) · [Source and checks](problems/seven-qubit-qutrit/reach/arxiv/reach.tar.gz)

[Tensor border rank in the pair kernel of a seven-qubit code](problems/seven-qubit-qutrit/border/border.pdf) rules out any nonzero limit of sums of three product states among directions missed by the code, its spin reversal and their weight-two Pauli images. The [plane test](problems/seven-qubit-qutrit/border/checks/README.md) can exclude all complex superpositions of three specified states. Code existence remains open. [Illustrated guide](problems/seven-qubit-qutrit/border/README.md) · [Source and checks](problems/seven-qubit-qutrit/border/arxiv/border.tar.gz)

[Local fields and pair constraints for a qutrit in seven qubits](problems/seven-qubit-qutrit/fields/fields.pdf) proves a lower bound after measuring one qubit and gives a graph test for states the error images could miss. The [calculator](problems/seven-qubit-qutrit/fields/checks/README.md) can exclude a whole complex span. The code question remains open. [Illustrated guide](problems/seven-qubit-qutrit/fields/README.md) · [Source and checks](problems/seven-qubit-qutrit/fields/arxiv/fields.tar.gz)

[A full-rank pair in the error kernel of a seven-qubit code](problems/seven-qubit-qutrit/cuts/cuts.pdf) proves two necessary conditions. Every nonzero state missed by the pair images has a full-rank two-qubit reduction. Its amplitudes cannot fit in one row and one column of any three-versus-four cut. The code question remains open. [Guide](problems/seven-qubit-qutrit/cuts/README.md) · [Test a span](problems/seven-qubit-qutrit/cuts/checks/README.md) · [Source and checks](problems/seven-qubit-qutrit/cuts/arxiv/cuts.tar.gz)

[Reconstructing qutrit codes in seven-qubit subspaces](problems/seven-qubit-qutrit/spaces/spaces.pdf) tests every qutrit in any given six-dimensional space closed under spin reversal. The solutions are empty, two opposite points or a great circle on a sphere. A rank test extends the procedure to larger inputs. Unrestricted existence remains open. [Guide](problems/seven-qubit-qutrit/spaces/README.md) · [Test a space](problems/seven-qubit-qutrit/spaces/checks/README.md) · [Source and checks](problems/seven-qubit-qutrit/spaces/arxiv/spaces.tar.gz)

</details>

**Resolution.** An exact isometry with all tests certified settles existence. A negative proof must cover every complex rank-three subspace, including degenerate and non-codeword-stabilized codes. A small numerical residual or a search limited to one encoding family cannot decide between dimensions two and three.

<a id="p15"></a>

### P15. Bell Threshold — two-qubit Werner locality at 69.2%

**Question.** For the singlet $|\psi^-\rangle=(|01\rangle-|10\rangle)/\sqrt2$, fix

```math
\rho=v|\psi^-\rangle\langle\psi^-|+(1-v)I_4/4,\qquad v=173/250.
```

Is every finite family of binary projective measurements on one copy Bell local without filtering or postselection? This tests whether noise at one specified visibility removes every Bell violation. The exact critical visibility is a separate question.

**Equivalent bound.** For spin directions $x_i,y_j\in S^2$ and outcomes $a,b\in\{-1,1\}$ the joint law is $(1-ab\,v\,x_i\cdot y_j)/4$. Each marginal is uniform. For a finite nonzero real matrix $M$ define the local limit and the real Grothendieck constant of order three by

```math
C(M)=\max_{\epsilon_i,\eta_j\in\{-1,1\}}
\left|\sum_{ij}M_{ij}\epsilon_i\eta_j\right|,\qquad
K_G(3)=\sup_{M,x_i,y_j}
\frac{\left|\sum_{ij}M_{ij}x_i\cdot y_j\right|}{C(M)}.
```

[Acín, Gisin and Toner](https://arxiv.org/abs/quant-ph/0606138) identify locality with $vK_G(3)\le1$. Indeed the finite local correlation polytope is the convex hull of the deterministic sign products. Its support inequalities give exactly this test, since flipping one party absorbs the minus sign. A shared fair flip of both outputs preserves each correlation and restores uniform marginals, hence the whole binary joint law. Trivial projectors can be handled by constant outputs.

**Answer, 24 December 2026. No.** The [finite Bell inequality](problems/werner-projective/paper/violation.pdf) uses one copy, binary projective measurements and all outcomes. Both parties take the positive zeros of $P_{2048}$ as heights with 4,096 equally spaced longitudes at each height, for $2^{22}$ settings per party. Equations (46)–(47) and [three integer tables](problems/werner-projective/violation/matrix.json) specify the exact unit vectors and the integer matrix. With $Q=|\sum_{ij}M_{ij}x_i\cdot y_j|$ the bounds are

```math
\begin{aligned}
Q &\ge 2^{80}(4196350/4196353)^2-2^{45},\\
C(M)&\le \left\lfloor 2^{80}\cdot691999/10^6\right\rfloor+2^{45},\\
173Q-250C(M)&\ge 55991375758124702711556903012226/17609378500609>0.
\end{aligned}
```

The [two computations](problems/werner-projective/violation/README.md) verify a spherical sign bound over arbitrary responses. They cover all intervening phases and amplitudes, with 654 regions for the graph comparisons and 30 closed latitude intervals. A positive quadrature rule transfers the bound to every signing. A limit through finite rules gives $K_G(3)>10^6/691999>250/173$. The [source archive](problems/werner-projective/paper/arxiv/violation.tar.gz) contains the manuscript, standalone verifier and data. The [audit record](problems/werner-projective/PRIOR.md) describes prior results, checked dependencies and limitations.

The exact threshold is still open. Combining the nonlocal bound with the [spherical model](problems/werner-projective/paper/band.pdf) gives

```math
0.69198527604950<v_c<0.691999,\qquad
1.44508879<K_G(3)<1.445117453523.
```

The [local construction](problems/werner-projective/band/README.md) uses the [earlier responses](problems/werner-projective/paper/werner.pdf) with new probabilities. It gives a whole-sphere rule at $0.691985276049$ by three Gaussian perturbations. Changing the probabilities with a common law on 47 latitudes beats the best guarantee under the original weights and the stated tail budget. Even with arbitrary probabilities, individual latitude laws and the exact absolute residual cost, these matched pairs give a guarantee below $0.691985541$. This family has been retired for the specified target.

The [earlier upper bound](problems/werner-projective/gain/README.md) uses the [positive transfer](problems/werner-projective/paper/transport.pdf), the small first moment estimate and the discrete searches of [Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/). It bounds the error between angles by conditioning on quadrature heights and estimating derivatives on all 4,096 intervals. Integer matrices of orders 570,000 and 2,450,000 certify nonlocality at $0.692317$ and $0.692316$. The earlier 77,500-setting test works at $0.692329$. These examples required visibility above $173/250$ for their certified violations.

**Finite Bell test, 21 December 2026.** On [Pokutta's two spiral grids](https://lemmata.iol.berlin/grothendieck-lower-bounds/) of size 49,152 the [new estimates](problems/werner-projective/paper/spiral.pdf) give $Q_\infty/C<1.445097841$ for the fixed matrix. A bound of $1.4451034$ holds uniformly for all nonzero real reweightings and three-dimensional strategies. For the normalized first three columns, $C\le17950985569572508881113493$ would certify nonlocality at the target. The new signing gives $C\ge17950847275605121507560570$. The [two calculations](problems/werner-projective/spiral/README.md) give $C\le18014270506371935024814489$ using the earlier conditional estimate. Whether this particular smaller matrix also violates at $173/250$ remains open.

**First moments of maximizing signs.** For the fixed degree-eleven Bell functional, the [first moment argument](problems/werner-projective/paper/stationary.pdf) gives $0.001<s<0.1$ at every positive maximum, where $s=1/2-\|\Pi_1((f+g)/2)\|_2/\sqrt{3}$ with probability area on the sphere. A maximizer with score at least $173/250$ must satisfy $0.004<s<0.1$. Both [integer calculations](problems/werner-projective/stationary/README.md) cover the continuous ranges. The new argument covers that interval, including simultaneous third and fifth angular moments with unrestricted relative phase.

**Sharp five-column result.** The [companion](problems/werner-projective/paper/five.pdf) proves $K_{d,5}=\sqrt2$ for every $d\ge2$ with arbitrary row counts. It classifies equality and gives a quantitative bound for sparse rows. The [two exact checks](problems/werner-projective/five/README.md) use 4,843 cases. For the Werner state this gives locality through $1/\sqrt2$ with five lines on one side. The six-line bound from the first paper is $0.692020$.

**Eight axes and sparse tests.** The [revised paper](problems/werner-projective/paper/weight.pdf) gives locality through $0.692007$ with at most eight axes on one side. Two [independent checks](problems/werner-projective/weight/README.md) cover all directions, including the intervals between angular nodes. They verify the correcting sign law and all 143 nontrivial row types. A majority correction gives $0.6920135$ with seven axes, or on specified pairs with at most seven per row or at most seven per column. At the target a violation requires absolute entry sum greater than $3.21879$ times its sign maximum. More than $0.5838\%$ of the absolute weight must lie outside the seven largest magnitudes per row and separately per column. For nine columns each must carry more than $0.0591\%$ of the total.

**Rank five.** The [factorization proof](problems/werner-projective/paper/rank.pdf) gives $C>0.692004 Q_3$ for every nonzero coefficient matrix of rank at most five with any number of rows and columns. The [two calculations](problems/werner-projective/rank/README.md) verify the comparisons over the full continuous domain. Any witness at $173/250$ needs coefficient rank at least six. In any factorization by weighted unit vectors, the average squared inner product with the product weights must be below $0.1992$.

**Angular constraints at the target.** The [sectoral theorem](problems/werner-projective/paper/sectoral.pdf) gives a sharp two-trace probability in $(0.367892968077,0.367892968079)$ for opposition of third angular moments at every pole with nonpositive first product. The fifth trace forces a strict increase. Four pairs attain a probability below $0.39583832$ in the three-trace relaxation. Both [exact replays](problems/werner-projective/sectoral/README.md) cover the sphere and the finite implication on 1,024 axes per side. The three-trace relaxation omits the constraints from the remaining traces.

**Cubic optimum and third moments.** The [cubic proof](problems/werner-projective/paper/cubic.pdf) determines the best odd cubic kernel on the two-sphere and gives $C>0.6921498\,Q_3$ on the stated finite rules. At $173/250$ a jointly measurable sphere model would need opposing third angular moments with probability at least $8/225$ under the convention of Section 7. Both [integer replays](problems/werner-projective/cubic/README.md) cover all boundary heights.

**Individual rotations.** For the degree-eleven functional the [symmetry proof](problems/werner-projective/paper/symmetry.pdf) gives a score below $0.691999$ if one response has a nonidentity rotation fixing its odd harmonics through degree eleven. The [two checks](problems/werner-projective/symmetry/README.md) cover orders three and five as well as the earlier orders. A jointly measurable sphere model at $173/250$ needs probability greater than $6.6\cdot10^{-6}$ on pairs with both projected responses asymmetric. Theorem 1.3 gives a finite version on $2^{22}$ axes per party. The unrestricted bound in the finite-test paper also covers pairs with trivial rotational stabilizers on both sides.

At $173/250$ a violation requires at least nine distinct lines on each side and at least six distinct nonzero magnitudes of cross inner products. The degree-eleven kernel in Section 8 excludes two collections of fixed responses even when the other party is unrestricted. The new proof bounds its maximum against **all** signs.

**Comparison.** The [IOL bounds](https://lemmata.iol.berlin/grothendieck-lower-bounds/) give $1.44434386422<K_G(3)<1.445215237167$. The [replay record](problems/werner-projective/PRIOR.md) describes the complete latitude check, the parts of the dyadic searches independently reproduced and the comparison with [Márton et al.](https://arxiv.org/abs/2611.22893). For the pinned 97-by-97 integer matrix the certified vector upper bound is below the score in Table 4. Neither of the two order-three integer files violates at the target. The same record compares the later bounds by [Correia](https://doi.org/10.5281/zenodo.25418786) and [Prospe Labs](https://github.com/Prospe-Labs/kg-window-bounds/tree/e8a22531146017c4fb24fffcdfc763ef281f414b).

**Resolution.** Nonlocality needs finite settings and a certified strict violation, for example a matrix and unit directions with $173|\sum M_{ij}x_i\cdot y_j|>250C(M)$, with a rigorous bound against every deterministic assignment. Locality requires a proof for all directions and finite family sizes that also recovers the marginals. The finite matrix above meets the nonlocality criterion. The minimum number of settings and exact critical visibility remain open.

<a id="p16"></a>

### P16. Rung to Rail — uniform gap of the two-leg spin-½ Heisenberg ladder

**Question.** Can the decoupled rung singlets be connected to the isotropic ladder along the following path while keeping a size-independent energy gap? For even $L$ rungs, $j$ modulo $L$, legs $a=1,2$ and spin operators $\mathbf S=\boldsymbol\sigma/2$, set

```math
H_L(t)=\sum_{j=1}^L\mathbf S_{1,j}\cdot\mathbf S_{2,j}
+t\sum_{j=1}^L\sum_{a=1}^2\mathbf S_{a,j}\cdot\mathbf S_{a,j+1}.
```

Counting eigenvalues with multiplicity, do there exist $\Delta>0$ and $L_0$ such that $E_1(L,t)-E_0(L,t)\ge\Delta$ for every even $L\ge L_0$ and every $t\in[0,1]$? Ground-state degeneracy gives zero under this convention.

**Isolated couplings.** The [CertifiedGaps leaderboard](https://sirui-lu.com/CertifiedGaps/leaderboard.html) uses unit leg strength and rung strength $J_\perp$. [PR 125](https://github.com/LionSR/CertifiedGaps/pull/125) reports six strong-rung points, down to $17/8$, and notes a platform-dependent failure of the full check. [PR 134](https://github.com/LionSR/CertifiedGaps/pull/134) reports a gap above 0.1435 at $J_\perp=1$ for even $L\ge32$. Both submissions were open at review. These points alone leave intervals uncovered.

**Full-path claim checked 11 December 2026.** Tim Kmecl’s [revised paper, Theorem 1.2](https://github.com/timkmecl/heisenberg-ladder-gap/blob/3962af6c65f00b32efe3f49eca3cb3af2994c77e/paper/ladder_gap.pdf) goes beyond [the isotropic version](https://doi.org/10.5281/zenodo.24870933). It claims a unique ground state and gap $\gamma_L(J_\perp)>\max(0.1134,0.054J_\perp)$ for every $J_\perp\ge1$ and even $L\ge32$. For $t>0$ our Hamiltonian is $t$ times that unit-leg Hamiltonian at $J_\perp=1/t$. The gap therefore exceeds 0.054 in the requested units. At $t=0$ the independent rungs have gap 1.

**Evidence and remaining review.** The [interval argument](https://github.com/timkmecl/heisenberg-ladder-gap/blob/3962af6c65f00b32efe3f49eca3cb3af2994c77e/paper/ray_section.tex) uses log-convexity to cover 49 intervals. The [revision](https://github.com/timkmecl/heisenberg-ladder-gap/commit/3962af6c65f00b32efe3f49eca3cb3af2994c77e) clarifies that the $0.054J_\perp$ estimate on $[1,3]$ uses individual interval bounds. The [Lean statement](https://github.com/timkmecl/heisenberg-ladder-gap/blob/3962af6c65f00b32efe3f49eca3cb3af2994c77e/LEAN_STATEMENT.md) gives 0.1134 throughout and the linear estimate for $J_\perp\ge3$, conditional on 531 grid enclosures and 49 trial bounds. The author reports [agreement of a second implementation](https://github.com/timkmecl/heisenberg-ladder-gap/blob/3962af6c65f00b32efe3f49eca3cb3af2994c77e/ray/second/compare.txt).

**Resolution.** The external argument addresses the full statement with common constants. Its inputs and proof have not been independently verified here. A refutation would require even $L_k\to\infty$ and $t_k\in[0,1]$ with gaps tending to zero. The coupling may vary with size.

<a id="p17"></a>

### P17. Exact two-copy value of the quantum cloning game

**Question.** The referee holds two qubits of an arbitrary state shared with Alice and Bob, who have finite local systems. An independent uniform pair of bits is disclosed to both players. Each applies a local channel depending on the pair and returns two qubits without communicating. For each coordinate $j$ the referee tests $R_j$ with Alice's output if $x_j=0$ and Bob's if $x_j=1$. The test projects onto $(|00\rangle+|11\rangle)/\sqrt{2}$. What is the supremum of the probability that both tests pass?

**Partial result checked on 1 January 2027.** Let $\tau$ be the largest root of $t^3-14t^2+47t-26$. [Naig and Fenner](https://arxiv.org/abs/2608.00930v1) proved the original interval. [Xiang](https://doi.org/10.5281/zenodo.25004547) and [Patel](https://github.com/ronak14p/two-copy-quantum-cloning-bound/tree/36b65a8decb1df7f700eb9398b5e58298096cb21) achieved $\tau/16$. [Peng](https://gist.github.com/Magicalliuning/8ddec46735b6663f0c617a4e298cca38/b6681c494f52cb47ac0bd0fc6f897e7fecd3debf) attributes the strategy to skippyssk. [Shifted Gram squares](problems/two-copy-cloning/paper/projection.pdf) improves the [signed correction](problems/two-copy-cloning/paper/correction.pdf) to $\omega_2<0.5748897384$. A [signed estimate from the two tables](problems/two-copy-cloning/paper/bellwords.pdf#page=11) gives $\omega_2\le\omega_{\rm c}<0.574889738306$. [Varying the accepted inputs](problems/two-copy-cloning/paper/increments.pdf) gives $\omega_{\rm c}<0.57488973659604$.

[A multiplier test](problems/two-copy-cloning/paper/orbits.pdf) gives $\omega_2\le\omega_{\rm c}<U=0.57488965882107157466$. The [gap](problems/two-copy-cloning/checks/interval-orbits.json) above the cycle is below $0.000074502616$. The [replay](problems/two-copy-cloning/certificate/orbits/README.md) uses two expansions. [Lean](problems/two-copy-cloning/lean/README.md) checks the implication given explicit word and moment hypotheses. The physical expansions are separate.

[The fourth-order response](problems/two-copy-cloning/paper/fourth.pdf) determines the leading loss for small matrix rotations at fixed multiplicity. Even after optimizing the quadratic corrections to the gates, the best invariant summand suffices. [Changes of optimal decoder](problems/two-copy-cloning/paper/reflections.pdf) identifies two transitions for a family of Hermitian controls as the question probabilities vary. The [remaining operator inequality](problems/two-copy-cloning/ROUTES.md) must cover all finite gate pairs at uniform weights.

[Combining signed coefficients of short words](problems/two-copy-cloning/paper/retained.pdf) previously gave $\omega_2\le\omega_{\rm c}<0.57488966429732551$. The [gap](problems/two-copy-cloning/checks/interval-short.json) above the strategy was below $0.000074509$. Keeping 6,276 signed constants and 548 slopes together reduces the last comparison to [four rational inequalities](problems/two-copy-cloning/certificate/short/README.md). The [Lean proof](problems/two-copy-cloning/lean/Cloning/Short.lean) verifies the four signs and the implication under the expansion and moment bounds.

[Optimal states and responses for a two-copy quantum cloning strategy](problems/two-copy-cloning/paper/decoders.pdf) determines the optimum for fixed cycle responses at every distribution. At uniform weights the next distinct eigenvalue is $9/16$. On the corresponding state, even simultaneous changes to both players’ responses by a no-signalling channel cannot improve any one question. At other weights both separate optima can hold while a joint change of state and responses wins more often. The [calculator](problems/two-copy-cloning/checks/decoders/README.md) provides exact score intervals and input witnesses. The [Lean results](problems/two-copy-cloning/lean/README.md#the-cycle-and-the-fixed-state-comparison) specify the hypotheses for the two comparisons.

[The trace comparison](problems/two-copy-cloning/paper/transfers.pdf) proves the cubic upper bound for accepted vectors satisfying two commutation conditions. It gives an explicit error estimate for nearby data. Its sharp coefficients concern the projection inequalities used in the proof. The [exact checker](problems/two-copy-cloning/checks/transfers/README.md) also works on individual inputs beyond those hypotheses. The remaining question is whether the corrected comparison holds for all matrices and all dimensions.

[Recognizing compatible readouts](problems/two-copy-cloning/paper/realizations.pdf) converts the commutations and angle restrictions into a finite semidefinite test on the channels. Total local dimension $16n$ suffices when the test passes on an input of dimension $n$, and the factor 16 is sharp. If the original bits are jointly measurable, the worst-case cost of enforcing the cloning angle restriction with the endpoint fixed is $1-\sqrt{7/8}$ in full diamond norm for $n\ge2$. The [verifier](problems/two-copy-cloning/checks/dilation/README.md) checks rational certificates of feasibility or obstruction. The [Lean development](problems/two-copy-cloning/lean/README.md#recognizing-compatible-channels) covers selected steps. The unrestricted interval is unchanged.

[Rounding finite word data](problems/two-copy-cloning/paper/rounding.pdf) gives the earlier endpoint $U_{\rm r}<0.57488973830424$ and $\alpha_m\le U_{\rm r}+1/(4k^2)$ at $m\ge 2^{340k+160}$. This bounds the finite tests relative to $U_{\rm r}$ and leaves their distance to the commuting value open. The Pauli word tests converge to the commuting-operator value. At length three the best bound still exceeds $0.57631533$. The [variational certificate](problems/two-copy-cloning/paper/variational.pdf) and the [earlier diagonal calculation](problems/two-copy-cloning/paper/charges.pdf) already gave $\omega_2<0.5749$, improving on [Magicalliuning’s reported upper bound](https://gist.github.com/Magicalliuning/2e888413f2180e41f4529c9c96f147dc/481af588ebe3726710d0e48082cae8b3b1624d73). The [verification record](problems/two-copy-cloning/PRIOR.md) covers the published bounds and earlier calculations. The [parity result](problems/two-copy-cloning/paper/parity.pdf) gives the exact cubic score when each mixed response predicts the referee parity perfectly on the component passing the other mixed question. It also lowers the upper bound for [commuting computational readouts](problems/two-copy-cloning/paper/readouts.pdf) to $0.57482785434$ when each player's four original tested bits commute. The cubic value is exact if one further pair for each mixed question has all squared principal cosines in $[0,9/16]\cup\{1\}$. [Weighted cloning with invariant supports](problems/two-copy-cloning/paper/supportweights.pdf) gives the full transition between one label and the three-cycle score at $s=(1+\sqrt{41})/2$ in Peng’s four-projection model when each label support is invariant under its own readout. [Magicalliuning proved the cubic value under Bell commutation](https://gist.github.com/Magicalliuning/aea098e66946a274e83fe2e06cb9a87a/5e35bb21874f85697d043c28662714644106d32d). This directory gives [a different proof and rank bounds](problems/two-copy-cloning/paper/compatibility.pdf). [Block permutations](problems/two-copy-cloning/paper/blocks.pdf) also have the exact cubic value. [Zhang and Cui](problems/two-copy-cloning/PRIOR.md#compatible-readouts-and-the-search-of-24-december-2026) obtain it for a larger class of compatible readouts. For [Clifford responses](problems/two-copy-cloning/paper/clifford.pdf) the optimum is $0.5722251821\ldots$. If one player can implement both tested mixed outputs with one joint channel, [the optimum is $9/16$](problems/two-copy-cloning/paper/fixed.pdf).

[A missing power sum and trace bounds](problems/two-copy-cloning/paper/moments.pdf) shows that a one-sided estimate using differences of separate trace functions requires degree $\Omega(n^{1/9})$ on the five matrices specified there, where $n$ is the input dimension of the four-setting test. The [Lean verification](problems/two-copy-cloning/lean/README.md#a-missing-power-sum-and-separate-trace-bounds) covers the seven integer examples and a finite cancellation construction. The dimension bound uses equal-weight quadrature. The full operator inequality remains open.

[Bit flips and near-optimal states](problems/two-copy-cloning/paper/angles.pdf) proves $\tau/16$ for two larger classes with commuting original bits. One allows an interval of angles between the endpoint bits and their conjugates. The other needs only one designated player per mixed question with the commutations in [Theorem 1.1](problems/two-copy-cloning/paper/angles.pdf#page=2). Both have the same optimal pure states up to local isometries. At score deficit $\delta$, the trace distance of the referee marginal to the optimal segment and the errors in the four accepted Schmidt lists are $O(\sqrt\delta)$. The input is within $O(\delta^{1/6})$ of the optimal family. The [scope of the Lean checks](problems/two-copy-cloning/lean/README.md#bit-flips-and-near-optimal-states) includes the signs of the primitive cubic polynomials.

[Commuting bit readouts without private qubits](problems/two-copy-cloning/paper/qubit.pdf) gives the exact score $0.571538751496186892\ldots$ when each side holds two qubits, applies unitaries and has four commuting original tested computational bits. Under the same bit assumption, if just one player lacks a private register the bound is $0.57229930625$. The [two interval checks](problems/two-copy-cloning/PRIOR.md#computational-readouts-without-private-registers) use different decompositions of the matrices.

[Few distinct Schmidt coefficients](problems/two-copy-cloning/paper/levels.pdf) gives a convergent family of lower bounds $p_k$ for the finite-player value with $\omega_2-p_k\le 2/(k+2)$. The test uses a prescribed grid of $k$ magnitudes for the two mixed branches and permits unbounded rank. With one common magnitude the bound improves to $p_1<0.57458457$. The [pairwise projection relaxation](problems/two-copy-cloning/checks/levels) exceeds $0.5756$ for every grid with $k\ge1157$. This prevents computing the limit by those constraints alone.

[Schmidt spectra](problems/two-copy-cloning/paper/schmidt.pdf) gives an equivalent four-setting problem. Combine the positive Schmidt coefficients remaining after both successful Bell contractions at the mixed challenges. The score is strictly below $0.574815$ if their ratio of largest to smallest is at most $17/12$. After normalizing the two nonzero branches separately, a ratio at most $13/10$ also suffices. This includes two rank-one branches. Theorem 8.1 gives a necessary condition on every initial segment of the ordered coefficients for any sequence approaching the unrestricted value. The [primary](problems/two-copy-cloning/checks/centered.py) and [independent](problems/two-copy-cloning/checks/centered_cross.py) verifiers check the integer factors.

The [product threshold](problems/two-copy-cloning/paper/product.pdf) for a rank-one input to that test is $0.57038075288506\ldots$ in probability units. The bound extends to any rank under a commutation condition on one side. When every pair of occupied labels is compatible, the threshold is in $(0.5733955,0.574]$. For rank at most two the same bounds hold if all incompatible pairs have zero joint entries. The [exact checks](problems/two-copy-cloning/checks/array_rank_exact.py) solve the coefficient equations in a polynomial quotient ring. The [support checks](problems/two-copy-cloning/checks/array_joint.py) also verify the rank-two example.

[Finite shifts](problems/two-copy-cloning/paper/shifts.pdf) determine the unpenalized threshold for compatible labels, and the threshold with the penalty when two specified maps on each side agree. Neither is attained in finite dimension. With arbitrary maps and all occupied label pairs compatible, the threshold at full penalty lies in $(0.57349,0.574]$ in probability units. It is strictly below the unpenalized threshold. The upper bound for all responses still requires control of incompatible pairs.

[Matching and compression](problems/two-copy-cloning/paper/matching.pdf) proves the sharp threshold $0.5741272645\ldots$ in probability units in the four-setting test when one player uses only one position label. The signs are free and the other player is unrestricted. Dropping the sign relation gives the larger sharp threshold $0.5749677418\ldots$, above the unrestricted upper bound. To reach the cubic score in the original test, each player’s position projections must vary on the input. Theorem 7.1 gives a separate sharp bound under two norm inequalities, including the case of partial isometries for both mean gates.

[A uniform neighborhood for orthogonal records](problems/two-copy-cloning/paper/neighborhood.pdf) treats [Peng’s equivalent game](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1#file-note07-md), in which two Bell tests accompany two tests of agreement with the referee in different bases. In a $10^{-6}$ operator-norm neighborhood of the reference triples on Alice’s side the score is at most $\tau/16$, attained at the center. Bob is unrestricted. For any fixed pair on Alice’s side with auxiliary dimension $m$, a semidefinite program of order $32m$ tests Bob’s optimum against each relevant threshold. The dimension of Alice’s auxiliary space remains unbounded.

[Two labels and a matrix inequality](problems/two-copy-cloning/paper/twolabels.pdf) determines the optimum in the four-projection formulation when each mixed projection uses at most two labels. It is $\tau/16$ for uniform questions. The product of the four cross signs must be positive to attain this score. A negative product gives at most $9191/16000$. With all four labels, [Theorem 2.1](problems/two-copy-cloning/paper/twolabels.pdf#page=5) gives an equivalent inequality for two real symmetric matrices with product zero and an orthogonal change of basis. The sign of that inequality remains open.

The [block-diagonal price theorem](problems/two-copy-cloning/paper/pinching.pdf) rules out restricting a sufficient semidefinite bound to a sum of matrices block diagonal for the two measurements. A three-dimensional example determines the minimum missing entry. For one rank-one record in each list the paper gives a sharp correction cost, with [rational checks](problems/two-copy-cloning/checks/pinching.py) and [selected Lean proofs](problems/two-copy-cloning/lean/Cloning/Pinching.lean). The obstruction leaves [the general comparison](problems/two-copy-cloning/ROUTES.md#restricting-the-price-to-the-two-block-structures) open.

The [two-direction theorem](problems/two-copy-cloning/paper/directions.pdf) gives the sharp three-cycle value with four labels available in both mixed tests. It requires two address directions to occur only at their own labels on both players in one test. The other mixed test is arbitrary. [Exact matrix tests](problems/two-copy-cloning/checks/directions.py) and [Lean](problems/two-copy-cloning/lean/Cloning/Directions.lean) check the finite comparisons and parts of the general argument. [The remaining support issue](problems/two-copy-cloning/ROUTES.md#keeping-two-address-directions-fixed) prevents a direct extension to arbitrary channels.

The [spectral paper](problems/two-copy-cloning/paper/spectral.pdf) determines the loss from polynomial majorants of Peng's signed spectral inverse in the two-label class. At degree $m$ the optimal threshold exceeds the sharp one by $\Theta(R^{-m})$, where $R>1$ and $R+R^{-1}=16w_{*}-4$. This also rules out uniform sharpness at bounded degree for the same test on all records. [Rational checks](problems/two-copy-cloning/checks/spectral.py) and [Lean](problems/two-copy-cloning/lean/Cloning/Spectral.lean) cover the example and parts of the scalar proof. A [separate example](problems/two-copy-cloning/ROUTES.md#changing-one-purification) rules out optimizing each pair of purifications separately.

The [address paper](problems/two-copy-cloning/paper/addresses.pdf) gives the quartic value $0.5722251821\ldots$ when one player uses four prescribed address projections on one mixed test. With two active labels on that test, two different one-player support conditions give the sharp cubic score. The paper also allows two extra labels on specified subspaces and gives intervals of weights and distances from the equality spaces. [Lean](problems/two-copy-cloning/lean/Cloning/Address.lean) checks the array inequality and parts of the projection argument. The [rounded elimination](problems/two-copy-cloning/checks/supports.py), [reverse elimination](problems/two-copy-cloning/checks/supports_cross.py) and [integer factor check](problems/two-copy-cloning/checks/supports_factor.cjs) verify the 94 positive matrices.

[Reading a mixed label](problems/two-copy-cloning/paper/private.pdf) proves that perfect recovery of one mixed label on just one private factor after acceptance forces a score below $0.5746$ in the four-projection representation. For scores of at least $0.574815$, every private measurement on either side for either test has error mass at least $31/130000$ of the total mixed mass. [Lean](problems/two-copy-cloning/lean/Cloning/PrivateLabel.lean) checks the comparison for pairs and scalar implications. The [first](problems/two-copy-cloning/checks/private.py) and [second](problems/two-copy-cloning/checks/private_cross.py) integer checks verify the matrix hypotheses.

[Regularity of matrix bounds](problems/two-copy-cloning/paper/regularity.pdf) proves a sharp limitation on a one-sided comparison in the four-projection model. For rules admitting a second-order Taylor expansion in the record amplitudes at zero, the best bound is the three-question relaxation value $0.5779564583\ldots$. A failure at the cubic score already occurs in dimension four with one label per list. In this class the actual optimum is $(5+\sqrt{17})/16$. Section 5 gives the same sharp score comparison for a class with four labels and possibly noncommuting measurements. [Lean](problems/two-copy-cloning/lean/Cloning/Regularity.lean) checks scalar parts of the proof.

[Polynomial matrix bounds](problems/two-copy-cloning/paper/prices.pdf) gives a finite test for each polynomial degree in the four-setting formulation. Some finite degree suffices at any threshold strictly above the variational bound. Degree two can fail even at $0.57625$. This concerns the proof method and leaves the unrestricted value open.

[Three questions](problems/two-copy-cloning/paper/faces.pdf) determines the attained value for every distribution supported on at most three questions, for any common qudit dimension. For qubits the uniform value on $01,10,11$ is $(1+\cos(\pi/9))/3$. [Section 4](problems/two-copy-cloning/paper/faces.pdf#page=6) gives the complex overlap region and a semidefinite test for lists with common responses on $01,10,11$. For four uniform questions the relaxation requiring separately realizable triples of accepted vectors excludes some matrices allowed by [Liuning Peng’s scalar test](https://gist.github.com/Magicalliuning/07934432379ae86d8ad68889e83bc37a/d2d8e202d38cfe2b7b247395af8b6a5ff2d32aa6). Both have value $0.577956458392241\ldots$. This exceeds the unrestricted upper bound.

[A linear bound for single Bell failures](problems/two-copy-cloning/paper/failures.pdf) shows that any gain over the cubic score is at most $7m/4$. Here $m$ is the mass of exactly one failure when rechecking the two accepted mixed branches with the endpoint decoders, normalized by the total mass of all four accepted branches. This improves on [Liuning Peng’s three-quarter power estimate](https://gist.github.com/Magicalliuning/5a684f7734c7ba735bf648c7bcc5634c/2c41654d395b51a5da307f1cd5a14ad113cee49f). At $m=0$ a permutation achieves the sharp threshold in every local Bell dimension. [Theorem 6.1](problems/two-copy-cloning/paper/failures.pdf#page=9) relates the Schmidt lists near equality. [Peng’s subsequent comparison](https://gist.github.com/Magicalliuning/b2160c09edb9c4d16c761066b38007fa/92d88c2d2efa1e4300b1d23dd72140d803907c0e) sharpens the coefficient to $1$ for qubits. The case of two positive errors remains open.

The paper [One-sided Bell rechecks](problems/two-copy-cloning/paper/oneway.pdf) separates $m=m_A+m_B$ by who passes alone. If $m_A=0$ or $m_B=0$, the maximum winning probability is exactly $\tau/16$. Equality under either assumption forces both errors to vanish. More generally, a gain $\epsilon>0$ would require $m_A\ge ((\epsilon+m_B/16384)/14)^3$ and the reflected inequality. The [Lean code](problems/two-copy-cloning/lean/Cloning/OneWay.lean) checks scalar implications under the analytic estimates.

[Unitary completions at one question](problems/two-copy-cloning/paper/completion.pdf) permits arbitrary local responses at 10. At 01 both players use the [six prescribed positions](problems/two-copy-cloning/paper/completion.pdf#page=2) for three labels, with arbitrary private unitaries. The fourth label may mix freely on the two remaining positions. The maximum is $\tau/16$. At equality the fourth label is either absent or switches whenever used in the accepted vector. The two free mixed vectors have matching Schmidt triples. The proof uses [two exact checks](problems/two-copy-cloning/checks/completion/README.md) and gives a loss for disagreement of the Bell tests. The [Lean results](problems/two-copy-cloning/lean/Cloning/Completion.lean) cover the conditional comparisons.

[Mixing two labels](problems/two-copy-cloning/paper/pairs.pdf) keeps the first two destinations for each inserted bit at 01. [Figure 1](problems/two-copy-cloning/paper/pairs.pdf#page=2) shows the two rules for the remaining labels. In the joint rule both labels may mix, with the probability of changing rows at most $1/4$ on every input in one row. In the separate rule one pair mixes freely and the other can switch with amplitude at most $20/101$. Each rule gives the exact maximum $\tau/16$ when used by both players. Responses at 10 remain arbitrary. At equality the nonzero Schmidt coefficients come in triples on both mixed questions. [Exact checks](problems/two-copy-cloning/checks/pairs/README.md) · [Lean scope](problems/two-copy-cloning/lean/README.md#mixing-two-labels-at-question-01)

[Address measurements](problems/two-copy-cloning/paper/cosines.pdf) gives two more sharp cases in the four-projection formulation. One imposes invariance on Alice in the first mixed test and on Bob in the second. The other allows noncommuting labels and matching addresses in all four measurements, with squared principal cosines at most $1/4$ or exactly one. [Equation (39)](problems/two-copy-cloning/paper/cosines.pdf#page=15) isolates five terms for which an unrestricted comparison must account. [Independent checks](problems/two-copy-cloning/checks/cosines/README.md) verify the 18 multipliers and 357 scalar coefficients. [Lean coverage](problems/two-copy-cloning/lean/README.md#address-measurements-and-the-quarter-bound) includes the four-address Fourier identity.

The unrestricted problem still allows the first two labels to move and imposes no amplitude bound. A comparison covering those responses, or a better strategy together with a matching upper bound, is still needed.

[Private records near equality](problems/two-copy-cloning/paper/records.pdf) recovers the shared labels of both free qubits directly from small single-failure mass and a score close to the cubic value. It also characterizes the scalar functions of the log Schmidt coefficients accessible on either private register with error of order $\sqrt\eta$. No Schmidt gap or preassigned reference is required.

[Rechecking the endpoints](problems/two-copy-cloning/paper/retest.pdf) starts with the accepted vectors at 00 and 11. For each mixed question, apply the test of the opposite player, followed by the other test. If all four second steps preserve the norm, the known value is optimal, with no extra conditions on the accepted mixed vectors. The result holds in every Bell dimension. On sequences tending to the benchmark, these losses vanish exactly when the single failures in the reverse test vanish. [Lean](problems/two-copy-cloning/lean/Cloning/Retest.lean) checks the crossed projection identity and parts of the argument.

[Endpoint agreement and the referee state](problems/two-copy-cloning/paper/trines.pdf) requires the vectors obtained on projecting the two endpoints toward each mixed question to agree. The resulting optimum is explicit for every $0<p<1/2$ when each endpoint has probability $p$ and each mixed question has probability $1/2-p$. Equality forces a coherent sum of rotated three-cycle states on orthogonal local spaces. The two-qubit referee marginals are characterized exactly. The [polynomial check](problems/two-copy-cloning/checks/trine_game.py) verifies the attaining family and [complex tests](problems/two-copy-cloning/checks/trine_frames.py) evaluate both directions of the matrix representation. [Section 8](problems/two-copy-cloning/paper/trines.pdf#page=17) excludes a proof at $0.5748311$ by any scalar polynomial majorant of the mixed inverse through degree three. The unrestricted sign of (15) at equal weights remains the target.

[A signed incidence matrix](problems/two-copy-cloning/paper/permutations.pdf) reduces the unrestricted question to bounding the largest singular value of explicit integer matrices defined by four permutations. The finite maxima of the squared norm divided by $64$ increase to the value along powers of two. The size needed by the simulation depends on the input strategy. Limiting the unnormalized integer amplitudes to $[-K,K]$ loses at least $1/(606208K^4)$ in the supremum, even with unrestricted permutation sizes.

[Three rows and weighted questions](problems/two-copy-cloning/paper/cyclic.pdf) gives the exact value with a common binary readout on both sides for probabilities $(p,1/2-p,1/2-p,p)$ from $p(39/100)=0.24793675\ldots$ through $1/2$. [Peng](https://gist.github.com/Magicalliuning/8ddec46735b6663f0c617a4e298cca38/b6681c494f52cb47ac0bd0fc6f897e7fecd3debf) proved the uniform case already with one such readout. The new uniform stability estimate uses both errors. [Lean](problems/two-copy-cloning/lean/Cloning/Cyclic.lean) checks the small-parameter comparison from norm estimates, the endpoint arithmetic and the final constants. The matrix identity is verified using [principal minors](problems/two-copy-cloning/checks/cyclic.py) and [reverse elimination](problems/two-copy-cloning/checks/cyclic_cross.py).

[Lean 4](problems/two-copy-cloning/lean/README.md) verifies attainment of $\tau/16$, the Naig–Fenner bound and the sharper inequality $\omega_2<0.577956458392242$ on the supremum over all finite channel strategies. It also proves the exact largest-root formula for all positive weights on $01,10,11$ and the [necessary disk inequality](problems/two-copy-cloning/lean/Cloning/Disk.lean). Both decoders see the entire challenge. The kernel checks the [channel reduction](problems/two-copy-cloning/lean/Cloning/Channels.lean). The stronger variational estimate has a written proof. Two applications of a three-question inequality bound the limiting squared norms of the accepted vectors. [Lean checks the finite comparison](problems/two-copy-cloning/lean/Cloning/BranchMass.lean). In the 254-family calculation, two implementations agree on all 345,296 coefficients before elimination. The [residual comparison](problems/two-copy-cloning/checks/reprice.py) bounds the five types of errors separately. [Lean](problems/two-copy-cloning/lean/Cloning/ResidualPrice.lean) checks the directional overlap estimate, a mixed-mass bound and the final arithmetic under explicit assumptions. The [integer pivots](problems/two-copy-cloning/checks/diagonal.cpp) certify positivity of the six matrices after diagonal subtraction. [Lean](problems/two-copy-cloning/lean/Cloning/Diagonal.lean) checks general matrix steps and the sharper arithmetic implication. The [earlier comparison](problems/two-copy-cloning/checks/interval-diagonal.json) uses the 254-family calculation. For the signed correction [two expansions](problems/two-copy-cloning/certificate/extended/README.md) agree on all 512,564 signed coefficients. The two rotation eliminations both give a bound below $0.574891572$. [Lean](problems/two-copy-cloning/lean/Cloning/Extended.lean) proves the signed correction and numerical comparisons under explicit hypotheses. The integer evaluations are external. The [shifted-square calculation](problems/two-copy-cloning/certificate/expanded/README.md) has 640,017 signed coefficients. The [Lean supplement](problems/two-copy-cloning/lean/Cloning/Projection.lean) proves the comparison with translated vectors, the one-sided eigenvector identity and the numerical implications under explicit assumptions. The physical variation and integer expansions are separate.

**Resolution criterion.** Give a dimension-independent upper bound and a matching strategy or rigorously convergent sequence, allowing coupled responses and every referee marginal. The restricted optima require extra hypotheses. [Evidence and remaining gap](problems/two-copy-cloning/README.md) · [Problem record](https://qiqc-op.com/problem/op_f92f25883c32f923/)
