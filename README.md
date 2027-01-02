# Open Physics

Public research notes on physics, with the papers, calculations and checks behind each stated result.

## Can a magnetic field tell us which spins are entangled?

**[Quantum Ruler](problems/quantum-ruler/README.md)** · [Seven papers by Nazeeh Abdul-Hadi](problems/quantum-ruler/paper/README.md) · [Interactive atlas](https://nazeeh111.github.io/quantum-ruler/#plateau) · [Magnetization paper](problems/quantum-ruler/docs/plateau.pdf) · [Reduced intervals paper](problems/quantum-ruler/docs/interval.pdf) · [Research assessment](problems/quantum-ruler/docs/research-status.md)

For a uniform antiferromagnetic spin ladder at zero temperature, a plateau extending to **48.1% of the saturation field** forces at least **68.86% of rungs** to be entangled. The [revised proof](problems/quantum-ruler/docs/plateau.pdf#page=6) eliminates both exchange strengths. A [BPCB experiment](https://arxiv.org/pdf/0804.2639#page=2) clears the ratio numerically, but resolves coupling between ladders. The percentage remains a model bound.

Why does the assumed pattern of bonds matter? Two independent chains with second-neighbor interactions can match the ladder’s entire bulk free energy. [Check the construction and try two finite readings](problems/quantum-ruler/docs/plateau.md#two-fields).

[![BPCB sensitivity at 6.4 tesla. Under a 3% response cap the required fraction of entangled rungs falls as the allowance for omitted interactions grows.](problems/quantum-ruler/docs/plateau.svg)](https://nazeeh111.github.io/quantum-ruler/#plateau)

A [magnetometer study of BPCB](https://arxiv.org/pdf/2002.10168#page=3) reports a low-field plateau. A single upper bound can locate entanglement on the rungs without fixing the common rung exchange. At 6.4 T a 3% response ceiling and [specified interaction limits](problems/quantum-ruler/docs/plateau.md) require at least **38.67% of rungs** to be entangled. Those limits are assumptions. The reported scatter does not establish a hard error bound.

**Can every cut be entangled while the interval is biseparable?** Yes. In an [ideal 8 T Ising fit](https://nazeeh111.github.io/quantum-ruler/#ising) at 7 K, every split of a 100,000-spin interval cuts an entangled neighboring pair. The same interval can be prepared by mixing states that isolate different spins. [Two spin averages](https://nazeeh111.github.io/quantum-ruler/#interval) can exclude such a mixture in a colder regime. The heat capacity experiment does not measure an entanglement length.

<details>
<summary>Five further studies by Nazeeh Abdul-Hadi</summary>

**How can a ladder need 386 spins when only neighbors are entangled as pairs?** [Explore the two-spin map](https://nazeeh111.github.io/quantum-ruler/#pair-map) · [Read the ladder paper](problems/quantum-ruler/docs/quantum-ruler.pdf)

At 70 mK in the **ideal zero-field model of DIMPY**, every nearest-neighbor pair is entangled. Every more distant pair is separable. Still, every decomposition of the full state into pure products must put positive weight on a group containing **193 consecutive complete rungs**, a nominal span of 144.08 nm. The [two published peak constraints](problems/quantum-ruler/docs/limits.md) admit an explanation with separate legs. A [matched neutron measurement](problems/quantum-ruler/docs/experiments.md) could rule out every such explanation in the material.

A second [paper by Nazeeh Abdul-Hadi](problems/quantum-ruler/docs/bonds.pdf) asks how many of the same copper bonds must lose entanglement on warming. A falling average can leave every entangled bond entangled. The paper identifies the extra measurement that would settle the difference.

**Which bonds lose entanglement and get it back?** Two fitted models of Yb₂Be₂SiO₇ predict that one bond orientation is separable from 3.25 to 4 T near 1.2 K. They disagree about which one. [Compare the field maps](https://nazeeh111.github.io/quantum-ruler/#yb), [test the sign](https://nazeeh111.github.io/quantum-ruler/#phase-pair) or read [Nazeeh Abdul-Hadi’s proof](problems/quantum-ruler/docs/revival.pdf). The prediction awaits an orientation-resolved measurement.

**Can every triple miss a large entangled group?** In a [28-spin thermal example](problems/quantum-ruler/docs/cut.pdf), every three-site measurement agrees with a single preparation of independent spins. Yet the dynamical response requires a group with at least three spins on each side of the cut. [Test both sides](https://nazeeh111.github.io/quantum-ruler/#both-sides).

**What does the neutron scan settle?** A [68-point copper nitrate analysis](problems/quantum-ruler/docs/scan.pdf) brackets the calibration needed to rule out explanations built entirely from groups of up to three spins. The reported uncertainty leaves the material question open. [Vary the gain and resolution](https://nazeeh111.github.io/quantum-ruler/#line-scan).

</details>

[Reproduce the calculations](problems/quantum-ruler/docs/reproduce.md) · [Experimental sources](problems/quantum-ruler/docs/evidence.md) · [LaTeX and arXiv source archives](problems/quantum-ruler/paper/README.md) · [Offline instrument](https://github.com/nazeeh111/quantum-ruler/releases/tag/v1.0.0)

**[Can a magnet remember a qubit?](problems/quantum-magnet/README.md)** Only 48 of 17,244 qubits in a proposed three-dimensional grid meet three X checks and three Z checks. [Inspect one junction](https://nazeeh111.github.io/open-physics/quantum-magnet/#view=contact) to see why it matters. A [thermal channel argument](problems/quantum-magnet/paper/incidence.pdf) rules out stretched-exponential storage with at most five checks per qubit in the stated CSS model. Six can suffice with a prescribed layout. Whether a repeating crystal can organize that protection remains [open](problems/quantum-magnet/FRONTIER.md).

## Can a wave through thousands of cells improve the Weaire–Phelan foam?

**[Explore Kelvin Atlas](https://nazeeh111.github.io/open-physics/)** · [Research paper](problems/kelvin/output/pdf/Collective-stability.pdf) · [Proof companion](problems/kelvin/output/pdf/Proof-companion.pdf) · [LaTeX sources](problems/kelvin/paper/README.md)

[![Kelvin Atlas. The eight cells of a Weaire–Phelan repeat separated to show their shared walls.](problems/kelvin/visual/kelvin-atlas.png)](https://nazeeh111.github.io/open-physics/)

A long wave can hide from every test on a single repeating block. The [all-frequency comparison](problems/kelvin/proofs/directions.md) rules out an infinitesimal instability at any wavelength under the [stated smooth geometry assumptions](problems/kelvin/investigations/geometry/README.md). The [interactive atlas](https://nazeeh111.github.io/open-physics/) lets you separate the cells, change the wavelength and inspect the bounds between samples.

**A local test with no common orientation.** Even when each ball of radius six chooses its own placement and names, an improving partition must fail a [quantitative comparison](problems/kelvin/investigations/patchfields/README.md) on a positive fraction of the observations to beat 5.28833. [Two exact calculations](problems/kelvin/investigations/patchfields/independent.md) checked 1,430,784 fine triangles of the reference. A [separate conditional result](problems/kelvin/investigations/orientation/linear.pdf) bounds the possible saving by the volume of the regions that fail a fixed test.

**How little wall area can equal-volume cells have?** Our [lower bound for arbitrary partitions](problems/kelvin/investigations/transportclock/README.md) and [explicit construction](problems/kelvin/investigations/refinement/refinement.pdf) place the optimum between **5.180253 and 5.288338993087124**. Explore the 50-by-50 sampling table behind the lower bound under **Bounds** in the atlas. The construction misses 5.28833. No global minimizer has been identified.

In high dimensions the optimum relative to an equal-volume ball [tends to √2](problems/kelvin/investigations/gaussian/gaussian.pdf). A [random lattice calculation](problems/kelvin/investigations/rays/README.md) shows how much area its flat walls cost. Moving the triple junctions then lowers the area while preserving every cell volume.

Two [388-cell foams](problems/kelvin/investigations/alternates/README.md) agree on every oriented neighborhood count through two wall crossings and still have different areas. Explore what changes on the third crossing in **Stacks → Dodecagon turns**. For a global test, [two distances on a finite graph](problems/kelvin/investigations/sampling/sampling.pdf) suffice in principle to bracket the optimum to any chosen positive tolerance. The search remains expensive.

[Results and limits](problems/kelvin/README.md) · [Volume penalty paper](problems/kelvin/investigations/profile/profile.pdf) · [Verification record](problems/kelvin/reviews/README.md) · [Replay the calculations](problems/kelvin/REPRODUCE.md) · [Download the research files](https://github.com/nazeeh111/open-physics/raw/refs/heads/main/problems/kelvin/output/Kelvin-research.zip)

---

## Can four bodies change shape at constant inertia?

**[Saari’s conjecture in space](problems/saari/README.md)** · Proposed four-body proof for arbitrary positive masses · General case open

[![A Newtonian tetrahedron changes shape. One edge shortens by 12.07 percent while inertia increases by just over one billionth.](problems/saari/visualization/tetrahedron.gif)](problems/saari/visualization/README.md)

The first **19 derivatives** of inertia vanish exactly at the start of this orbit. One edge shrinks by **12.07%**. The twentieth derivative gives away the change. Two independent interval calculations certify that inertia increases throughout the animation.

**Can a moving frame keep predicting the other bodies?** For five or more bodies, the [proposed proof](problems/saari/paper/affine.pdf) rules out constant inertia from a generic spatial starting shape if every body keeps its coordinates in that frame. [Watch one prediction fail](problems/saari/visualization/six.gif) · [Read the Lean rank criterion](problems/saari/lean/Saari/AffineTest.lean).

**A sharp test for rotation.** Look at every pair of bodies. If each squared distance has zero derivatives of orders 1 through 4 at one instant, the whole system rotates rigidly. [Lean 4 verifies this for arbitrary positive masses](problems/saari/lean/Saari/DistanceDerivatives.lean). [Watch three derivatives fail](problems/saari/visualization/three.gif) · [Read the proof](problems/saari/paper/shape.pdf).

**The 32nd derivative.** Seven bodies leave a plane immediately. Their first 31 inertia derivatives vanish exactly. [The next one is negative](problems/saari/checks/contact/turning.md). The [34-page paper](problems/saari/paper/observation.pdf) explains how that same list, completed by the initial value and the 32nd derivative, can locally identify all 33 relative state coordinates up to rotation.

**Can one edge triple?** For every $N\ge3$, the [paper on high-order contact](problems/saari/paper/contact.pdf) constructs nonconstant orbits with zero angular momentum and exactly the same inertia at any $4N-6$ prescribed times. In the [five-body example](problems/saari/checks/contact/README.md) one edge more than triples while relative inertia changes by less than $10^{-20}$.

**What happens as the masses get smaller?** With a bounded distance ratio at one instant and successively smaller masses from the third body onward, the [ordered-mass paper](problems/saari/paper/hierarchy.pdf) proposes a sharp limit of seven bodies. If the largest mass also dominates the second, the limit drops to five. [Watch both certified rotations](problems/saari/notes/restricted/README.md).

The proposed spatial four-body proof is open for review. Lean verifies the mechanical reductions, a polynomial test for changing inertia and a [four-group obstruction](problems/saari/notes/clusters/centers.md) for any finite body count. The full algebraic proof still needs independent verification.

[Illustrated guide](problems/saari/paper/inertia.pdf) · [Four-body paper](problems/saari/paper/saari-four.pdf) · [Proof map](problems/saari/notes/geometry/README.md) · [Lean 4](problems/saari/lean/README.md) · [Replay the checks](problems/saari/VERIFY.md)

---

## Can two zero-capacity qubit channels transmit together?

**[The qubit superactivation problem](problems/qubit-capacity/)** · General case open

[![The depolarizing channel with half damping has positive capacity below 25 percent total Pauli error. The depolarizing channel's solo sign at 24.365 percent is open.](problems/qubit-capacity/transition/threshold.png)](problems/qubit-capacity/)

The depolarizing channel alone transmits at **22.14489% total Pauli error**. [The new lower bound](problems/qubit-capacity/transition/main.pdf) combines four observables on three qubits with a [reproducible interval certificate](problems/qubit-capacity/checks/strip/).

At **24.365% total Pauli error**, the depolarizing link can transmit quantum information when paired with half-amplitude damping. The damping link has zero capacity alone. If the depolarizing link does too, this pair answers the question. [Lean verifies the joint threshold](problems/qubit-capacity/checks/goel/Threshold.lean) and isolates the missing solo inequality.

**[Can one input certify quantum capacity?](problems/qubit-capacity/occupancy/)** A single state that reaches a protected receiver subspace with high enough probability yields a code for an unknown qubit. The [23-page proof](problems/qubit-capacity/occupancy/main.pdf) gives a test for every finite-dimensional memoryless channel and a version for one-way distillation.

[Two explicit Pauli channels](problems/qubit-capacity/biased/) have **zero stabilizer capacity** even though their environments cannot reproduce the receiver. The [strong converse](problems/qubit-capacity/graph/) also covers arbitrary subsets of a stabilizer basis. Whether general codes can transmit on either channel remains open.

[Main paper](problems/qubit-capacity/paper/capacity.pdf) · [Two thresholds with a visible loss flag](problems/qubit-capacity/flags/) · [Exact checks](problems/qubit-capacity/checks/README.md) · [Formal coverage](problems/qubit-capacity/lean/README.md) · [Literature audit](problems/qubit-capacity/PRIOR.md)

---

**[Yang–Mills spectra from Euclidean measurements](problems/yang-mills-existence-mass-gap/transfer/README.md)** · How much can an entire time slice remember when every pair of links looks nearly independent? A [sharp correlation theorem](problems/yang-mills-existence-mass-gap/transfer/output/pdf/angles.pdf) gives the exact answer for ordered lists and a [gapless example](problems/yang-mills-existence-mass-gap/transfer/checks/angles.py) shows why individual measurements can mislead. The [lattice paper](problems/yang-mills-existence-mass-gap/transfer/output/pdf/band.pdf) computes the first physical band at strong coupling. The four-dimensional continuum mass gap remains open.

**How much correlation can two complementary measurements reveal?** On a qubit and a qutrit, their two classical mutual informations sum to at most the quantum mutual information. The [computer-assisted preprint](problems/cqc-2x3/paper/cover.pdf) covers every rank and characterizes equality. [Six-page guide](problems/cqc-2x3/paper/reader.pdf) · [Two states with identical data](problems/cqc-2x3/checks/preparation/README.md) · [Lean proof through purity $0.6721$](problems/cqc-2x3/lean/Current.md) · [How many rectangles suffice?](problems/cqc-2x3/paper/selection.pdf) · [Fourteen sharp bias tests](problems/cqc-2x3/lean/Horizon.md) · [Proof and formal status](problems/cqc-2x3/README.md)

The [parallel QSP tradeoffs preprint](problems/parallel-qsp/tradeoffs/paper/tradeoffs.pdf) asks how parallel depth savings affect measurements. At full degree $2kq$ the worst log cost of one product has order $k\log(2q)$ for exact or fixed small relative error and order $k$ for fixed small additive error. A construction gives a uniform exact bound of $q(\log(4q))^C$ per additional thread. At fixed statistical accuracy a specified model of local polynomial measurements and cyclic tests needs order $k$ rounds.

For two quadratic slots the [short paper](problems/parallel-qsp/tradeoffs/quadratic/two.pdf) gives the exact maximum $W(2,2)=6.639239662064\ldots$ and the effect of a small change in the response. The [worked guide](problems/parallel-qsp/tradeoffs/START.md) explains what the factorization cost means for a measurement.

The [illustrated guide](problems/parallel-qsp/tradeoffs/guide/guide.pdf) follows a root assignment through to its shot budget. Three shorter studies cover [three root locations and exponential rates](problems/parallel-qsp/tradeoffs/rates/rates.pdf), [roots in a vertical strip](problems/parallel-qsp/tradeoffs/strip/strip.pdf) and [changes of degree](problems/parallel-qsp/tradeoffs/shifts/shifts.pdf). Each has its own examples, verifier and source archive.

The sharp power of the slot degree is now known for [four moving root locations](problems/parallel-qsp/tradeoffs/clusters/clusters.pdf). One [certified example](problems/parallel-qsp/tradeoffs/clusters/README.md) reduces the amplitude cost from about 32 trillion to 18.03 or less. Two papers explain what [a short list of moments](problems/parallel-qsp/tradeoffs/moments/moments.pdf) reveals and [what changes if one moment is missing](problems/parallel-qsp/tradeoffs/pressure/pressure.pdf).

At three root locations, [six norm evaluations](problems/parallel-qsp/tradeoffs/triangles/triangles.pdf) can certify an optimal equal-degree split. The [solver](problems/parallel-qsp/tradeoffs/triangles/README.md) handles multiplicities in binary. One unused place can force an extra row type. The [degree-cap paper](problems/parallel-qsp/tradeoffs/caps/caps.pdf) gives the worst leading power at three and four locations across all feasible caps.

[Factor a polynomial and check the answer](problems/parallel-qsp/tradeoffs/factor/README.md) from root counts or coefficients. At the same degree, keeping the cycle sign even on failure can reduce the required trial count by a factor above 4.6 million in [a four-slot example](problems/parallel-qsp/tradeoffs/readout/readout.pdf). The comparison fixes separate placement of the endpoints and specifies the observations available to each estimator.

For [arbitrary complex roots](problems/parallel-qsp/tradeoffs/saving/saving.pdf) the worst optimal product of the factor norms grows at most as $(Cq^{1-c})^{k-1}$, with absolute $c>0$ and $C$. The exact power is open. In a separate [copy estimation problem](problems/parallel-qsp/tradeoffs/copies/copies.pdf), a degree-132 spectral window requires between 1,692,801 and 1,693,300 copies at error 0.01 and 95% confidence, allowing any joint measurement.

With two factors and **all roots real**, the [sharp worst power is one half](problems/parallel-qsp/tradeoffs/realroots/realroots.pdf). This includes repeated roots and roots outside the interval. For [at most four distinct locations](problems/parallel-qsp/tradeoffs/leading/leading.pdf), even if complex, the leading term is $3.68343057\ldots$ times the square root of the amplitude degree. A different [all-width theorem](problems/parallel-qsp/tradeoffs/exterior/exterior.pdf) gives the sharp degree exponent when all nearby roots lie in outward sectors.

With [many factors and real roots](problems/parallel-qsp/tradeoffs/manyreal/manyreal.pdf), the worst logarithmic cost divided by $k\log q$ lies between $1/4-o(1)$ and $1/3+o(1)$ when both parameters grow. The [factorizer](problems/parallel-qsp/tradeoffs/factor/POLISH.md) now supports a resumable search with a continuous check against cyclic assignment. For a [Gaussian purity window](problems/parallel-qsp/tradeoffs/factor/purity/purity.pdf), two rank-four spectra determine the largest positive and negative trace errors.

For [regularly distributed real roots](problems/parallel-qsp/tradeoffs/quantiles/README.md), the cost per factor can stay bounded as degree grows. A thousand roots of modulus 1,000 add less than 0.001 to the [effective count](problems/parallel-qsp/tradeoffs/effective/README.md), which also controls [complex roots](problems/parallel-qsp/tradeoffs/compression/README.md). A [comparison of two solvers](problems/parallel-qsp/tradeoffs/factor/compare/README.md) checks minimizing assignments on heat filters up to amplitude degree 2,046.

How much can [one question about the roots](problems/parallel-qsp/tradeoffs/quota/README.md) prove? With three real locations it can miss a factor of order $\sqrt D$. When [most roots are distant](problems/parallel-qsp/tradeoffs/compression/README.md), a sorting algorithm attains the sharp leading constant at small effective counts. Both studies include example files, verifiers and finite Lean proofs.

The [many-factor bound for complex roots](problems/parallel-qsp/tradeoffs/frontier/frontier.pdf) puts the leading coefficient of $k\log q$ between $1/4$ and $1/3$. The lower coefficient is sharp if the log cost of separating all the linear factors, divided by $k$, grows more slowly than any positive power of $q$. The [real-root proof](problems/parallel-qsp/tradeoffs/radial/radial.pdf) gives a strict but nonnumerical improvement over $1/3$.

[When is the exact normalization cost known?](problems/parallel-qsp/tradeoffs/RESULTS.md) With a limit on the loss from separating all the linear factors, one exceptional root determines the exact worst cost throughout an initial interval. The [paper](problems/parallel-qsp/tradeoffs/alignment/alignment.pdf) locates the first failure. A [checked factorizer](problems/parallel-qsp/tradeoffs/alignment/algorithm/README.md) certifies 60 small optima and compares two assignments on fourteen larger filters. A [separate study](problems/parallel-qsp/tradeoffs/orders/orders.pdf) asks how to split roots when the factors can be regrouped later.

[One quartic, four exact costs](problems/parallel-qsp/tradeoffs/comparison/README.md) shows how a positive mixture, a signed sum and an extra slot reduce the weight of the same polynomial approximation task. [A short certificate](problems/parallel-qsp/tradeoffs/twosites/README.md) determines the hardest multiplicity split between two root locations at degree $10^{24}$.

[Results and limits](problems/parallel-qsp/tradeoffs/README.md) · [Factorizer and certificates](problems/parallel-qsp/tradeoffs/software/README.md) · [Formal bounds](problems/parallel-qsp/tradeoffs/bridge/README.md) · [LaTeX and data](problems/parallel-qsp/tradeoffs/paper/arxiv/tradeoffs.tar.gz)

**[The sharp exponent for parallel QSP](problems/parallel-qsp/paper/circles.pdf)** is one half for two threads, with arbitrary complex roots. At response degree $2D$ the worst minimum over single exact products is $D^{1/2+o(1)}$. A bound by a constant times $\sqrt D$ remains open. For a [degree-252 heat filter](problems/parallel-qsp/ratios/) a 736-byte certificate identifies the cheapest split among more than $10^{36}$ choices. The [Lean proof](problems/parallel-qsp/lean/PQSP/Ratio.lean) verifies the endpoint criterion and the optimality test.

[When balanced polynomial factors cost a square root](problems/parallel-qsp/paper/loss.pdf) finds a sharp limiting constant for a class allowing every root to be distinct. The condition bounds the log cost of separating the polynomial into individual linear factors by $D^\delta$ for any fixed $0<\delta<2/3$. [Thirty exact examples](problems/parallel-qsp/limits/) show how moving a cluster by order $1/D$ changes the cheapest balanced split.

[Two interior probes](problems/parallel-qsp/paper/probes.pdf) suffice for exact two-thread optima on [14 spectral windows](problems/parallel-qsp/probes/). At degree 140 the ideal trial rule gives 389,414 for cyclic assignment, 128,459 for the optimal split and at most 73,781 if one serial term is allowed in a signed mixture. [The formal tests](problems/parallel-qsp/lean/PQSP/Probes.lean) state the conditions for certifying a minimum.

[Parallel quantum signal processing](problems/parallel-qsp/) has a polynomial bound for one exact product at any fixed width. At two threads the [lower family](problems/parallel-qsp/paper/endpoints.pdf) costs about $3.68343\sqrt D$. The [strip theorem](problems/parallel-qsp/paper/packets.pdf#page=11) proves this constant is sharp if at most five amplitude roots lie outside $|\Re z|\le1/\sqrt2$. A [short optimality test](problems/parallel-qsp/packets/) certifies selected inputs with up to 2,048 distinct locations. The constant for arbitrary roots remains open.

When absolute imaginary parts vary with a fixed slope limit below one over the interval, the [worst two-factor exponent stays at one half](problems/parallel-qsp/paper/lift.pdf). A [Lean proof](problems/parallel-qsp/lean/PQSP/Heat.lean) covers the exact optimum for a paired family. On a [degree-4,092 heat filter](problems/parallel-qsp/lift/) the best split cuts the ideal trial rule from 204,945 to 80,593. A positive mixture of powers needs 73,780 under the same rule.

For roots on the interval, the [worst two-thread exponent is one half](problems/parallel-qsp/paper/angles.pdf), even with arbitrary multiplicities and gaps. The proof gives $D^{1/2+o(1)}$, leaving the constant-factor question open. The [near-end filters](problems/parallel-qsp/edges/) show why minimizing one derivative can give the wrong answer.

A [sparse set of representative roots](problems/parallel-qsp/paper/mesh.pdf) gives a stronger bound when their angles cover the interval with small gaps. [The cosine study](problems/parallel-qsp/paper/waves.pdf) explains when a single product can beat a signed sum that also has access to serial polynomials. At frequency 4096 the [cosine filter](problems/parallel-qsp/tones/) wins by a factor above 391 under the specified trial rule. The [Gaussian example](problems/parallel-qsp/combs/) favors a mixture.

The [unequal degree paper](problems/parallel-qsp/paper/mismatch.pdf) shows how sharing nine roots as evenly as possible stays optimal through odd power 2983 and loses at 2985. The [certified comparisons](problems/parallel-qsp/mismatch/) show why the three trials saved there matter less than choosing the estimator. The paper also gives a limiting cost and a sharp bound when one factor is small. [Source package](problems/parallel-qsp/paper/arxiv/mismatch.tar.gz)

The [Chebyshev paper](problems/parallel-qsp/paper/powers.pdf) shows why a root split that wins at every sampled peak can lose between samples. With four roots the best split changes at odd power 17. See the [worked example and 53 certificates](problems/parallel-qsp/powers/) or the [source package](problems/parallel-qsp/paper/arxiv/powers.tar.gz).

The [interval count paper](problems/parallel-qsp/paper/spread.pdf) bounds the optimal two-thread cost by $D^{5/6+o(1)}$ when a subpolynomial number of markers meets all its test intervals. The [marker examples](problems/parallel-qsp/orbits/) show why the count and the optimum can move in opposite directions. A squared Chebyshev filter needs about 85 markers per 100 roots. Squaring the filter again requires a marker for every distinct root, yet two identical halves cost one. [Source package](problems/parallel-qsp/paper/arxiv/spread.tar.gz)

The [root allocation paper](problems/parallel-qsp/paper/windows.pdf) gives an upper exponent of $11/13+o(1)$ when the number of distinct roots grows at most as a fixed power of $\log D$. The [optimizer](problems/parallel-qsp/reflection/) certifies the best split of a degree-108 Gaussian filter among about 973 trillion choices. Only 126 representatives reach the final comparison.

The [stability paper](problems/parallel-qsp/paper/stability.pdf) bounds cost independently of degree when the algorithm can choose a nearby response. Two [degree-16,386 filters](problems/parallel-qsp/rings/) agree to over 83,600 bits in uniform error yet their ideal direct trial bounds differ by a factor of about 1,024. The [previous paper](problems/parallel-qsp/paper/energy.pdf) solves a family of Chebyshev filters exactly. A [separate solver](problems/parallel-qsp/countcuts/) handles binary multiplicities.

[Question and status](RESEARCH_PLAN.md#parallel-qsp) · [Contributions and limits](problems/parallel-qsp/README.md) · [Optimization and benchmarks](problems/parallel-qsp/software/README.md) · [Lean 4](problems/parallel-qsp/lean/README.md) · [First source](problems/parallel-qsp/paper/arxiv/direct.tar.gz) · [Second source](problems/parallel-qsp/paper/arxiv/endpoints.tar.gz) · [Third source](problems/parallel-qsp/paper/arxiv/quantitative.tar.gz) · [Fourth source](problems/parallel-qsp/paper/arxiv/energy.tar.gz) · [Fifth source](problems/parallel-qsp/paper/arxiv/stability.tar.gz) · [Sixth source](problems/parallel-qsp/paper/arxiv/windows.tar.gz)

The [single-entry QSP preprint](problems/multivariable-qsp/paper/projection.pdf) determines exactly which Laurent polynomials occur as the upper-left entry of a single-qubit multivariable circuit at a prescribed length. For algebraic coefficients it recovers all possible complements up to phase and gives a circuit for each, or certifies impossibility. [Physics Commons](https://github.com/OpenRSI-Foundation/physics-commons/issues/4138#issuecomment-7920076756) also gives the basic finite reduction. Lean verifies the exact lengths, greedy synthesis and a bivariate example where the norm identity holds but every circuit fails.

[A48 · Single-entry question](RESEARCH_PLAN.md#mqsp) · [Criterion and contributions](problems/multivariable-qsp/README.md) · [Exact solver and certificates](problems/multivariable-qsp/checks/README.md) · [Lean 4 proof](problems/multivariable-qsp/lean/README.md) · [LaTeX and ancillary files](problems/multivariable-qsp/paper/arxiv/projection.tar.gz) · [Prior work](problems/multivariable-qsp/PRIOR.md)

The [quantum charging preprint](problems/battery-locality/paper/locality.pdf) proves $F(k)=\Theta(\sqrt{k})$ for battery terms on at most $k$ sites. The upper bound allows arbitrary finite auxiliaries and uses the operator norm of the whole charger. A variation on Mathew’s complete graph attains $\sqrt{k+1}$ for every $k\ge2$. The optimal constant remains open.

[P3 · Statement](RESEARCH_PLAN.md#p3) · [Proof and checks](problems/battery-locality/README.md) · [Lean 4 proof](problems/battery-locality/lean/README.md) · [LaTeX source](problems/battery-locality/paper/arxiv/locality.tar.gz) · [Prior work](problems/battery-locality/PRIOR.md)

A [companion study of initial entanglement](problems/battery-entanglement/README.md) gives the exact cost curve for Mathew’s matching battery. To reach power of order $\sqrt k$ with one active site per charging term, chargers with two energies need order $k$ initial bits. General static chargers need order $\log k$ bits in a fixed positive time window. Longer protocols attain this order of peak and average power from a product start. [Illustrated guide](problems/battery-entanglement/paper/guide.pdf) · [Manuscript](problems/battery-entanglement/paper/initial.pdf) · [Reproduction](problems/battery-entanglement/README.md#reproduce-the-result)

The [Werner-state preprint](problems/werner-projective/paper/violation.pdf) gives a **Bell violation at $v=173/250$** on one copy with binary projective measurements and all outcomes retained. The integer inequality has $2^{22}$ settings per party. The certified ratio of classical bound to vector score is below $0.69199998948$. The proof also gives $K_{\mathrm G}(3)>10^6/691999$ by a limit through finite menus. [LaTeX and data](problems/werner-projective/paper/arxiv/violation.tar.gz) · [Two verification paths](problems/werner-projective/violation/README.md)

Together with the [whole-sphere local model](problems/werner-projective/paper/band.pdf), this places the exact projective threshold in $0.69198527604950<v_c<0.691999$. The [earlier upper bound](problems/werner-projective/paper/gain.pdf) used Pokutta’s dyadic searches and the [transport proof](problems/werner-projective/paper/transport.pdf). Its finite examples violate at $0.692317$ and $0.692316$. [Earlier source and data](problems/werner-projective/paper/arxiv/gain.tar.gz) · [Checks](problems/werner-projective/gain/README.md)

The [local model](problems/werner-projective/paper/band.pdf) uses one direction randomization on 47 latitudes and a change in the probabilities of the response pairs. Three Gaussian steps give a full-sphere local model at $0.691985276049$. The paper also bounds the best guarantee from these matched pairs with separate latitude laws. [Source and data](problems/werner-projective/paper/arxiv/band.tar.gz) · [Two exact checks](problems/werner-projective/band/README.md)

For [Pokutta's 49,152-setting matrix](https://lemmata.iol.berlin/grothendieck-lower-bounds/), the [spiral grids paper](problems/werner-projective/paper/spiral.pdf) bounds the published vector score divided by the classical maximum between $1.4400098$ and $1.445097622$. The lower estimate uses the dyadic result. An upper bound of $1.4451034$ holds for every nonzero real reweighting of the eleven blocks and every three-dimensional strategy. The smaller spiral matrix's ratio remains undecided at $250/173$. [Source and data](problems/werner-projective/paper/arxiv/spiral.tar.gz) · [Checks](problems/werner-projective/spiral/README.md)

The [earlier first moments paper](problems/werner-projective/paper/stationary.pdf) restricts a potential maximizer of one degree-eleven Bell functional. A score of $0.692$ or higher at the maximum would require $0.004<s<0.1$, where $s$ measures the loss of the first moment from the hemisphere value. [Source and data](problems/werner-projective/paper/arxiv/stationary.tar.gz) · [Checks](problems/werner-projective/stationary/README.md)

The [eight-axis model](problems/werner-projective/paper/weight.pdf) gives locality through $0.692007$ if either party uses at most eight axes. A separate model works through $0.6920135$ for seven axes and for the specified pairs in sparse tests. At $173/250$ a violation requires [coefficient rank at least six](problems/werner-projective/paper/rank.pdf) and absolute entry sum greater than $3.21879$ times the sign maximum. [Source](problems/werner-projective/paper/arxiv/weight.tar.gz) · [Checks](problems/werner-projective/weight/README.md)

For every nonzero coefficient matrix of rank at most five the sign maximum exceeds $0.692004$ times the three-dimensional vector maximum. [Source](problems/werner-projective/paper/arxiv/rank.tar.gz) · [Independent calculations](problems/werner-projective/rank/README.md)

The [sectoral harmonics paper](problems/werner-projective/paper/sectoral.pdf) shows that a local model at $173/250$ would require opposing third angular moments on more than $36.7892\%$ of its draws, simultaneously for all poles specified in Theorem 1.1. The finite version gives more than one third on a menu of 1,024 axes per party. [Source and data](problems/werner-projective/paper/arxiv/sectoral.tar.gz) · [Exact checks](problems/werner-projective/sectoral/README.md)

The [cubic paper](problems/werner-projective/paper/cubic.pdf) determines the optimal continuous odd cubic test. Its ratio is between $1.4288971157891$ and $1.4288971157893$. It also proves a necessary condition on third angular moments at $173/250$, with a finite version on $1024$ axes per side. [Source](problems/werner-projective/paper/arxiv/cubic.tar.gz) · [Exact checks](problems/werner-projective/cubic/README.md)

The [symmetry paper](problems/werner-projective/paper/symmetry.pdf) shows that some hidden variables in any jointly measurable model at $173/250$ would need asymmetric low-degree responses on both sides. It also gives a finite analogue. [Source](problems/werner-projective/paper/arxiv/symmetry.tar.gz) · [Two exact checks](problems/werner-projective/symmetry/README.md)

The [five-column companion](problems/werner-projective/paper/five.pdf) proves the sharp ratio $\sqrt2$ for any number of rows, in every real dimension at least two. This gives Werner locality up to $1/\sqrt2$ with five lines on one side. [Source](problems/werner-projective/paper/arxiv/five.tar.gz) · [Exact checks](problems/werner-projective/five/README.md)

[P15 · Answer](RESEARCH_PLAN.md#p15) · [Proof and checks](problems/werner-projective/README.md) · [Source and data](problems/werner-projective/paper/arxiv/violation.tar.gz) · [Earlier bounds and replay scope](problems/werner-projective/PRIOR.md)

The [two-copy quantum cloning game](problems/two-copy-cloning/README.md) remains open. The three-cycle strategy scores $0.5748151562\ldots$. A [signed upper bound](problems/two-copy-cloning/paper/orbits.pdf) gives $\omega_2\le\omega_{\rm c}<0.57488965882107157466$ for arbitrary coupled responses. The gap is below $0.000074502616$.

[How much does changing the gates cost?](problems/two-copy-cloning/paper/fourth.pdf) The fourth-order formula optimizes the state and one player’s responses. A [calculator](problems/two-copy-cloning/checks/fourth/README.md) evaluates the leading loss even when the input matrices hide independent blocks. [What remains open](problems/two-copy-cloning/ROUTES.md).

[Optimal states and responses for a two-copy quantum cloning strategy](problems/two-copy-cloning/paper/decoders.pdf) asks what happens if only the state or only the responses can change. At the three-cycle solution, neither change alone helps, even if both players change their responses together. A [calculator for other question distributions](problems/two-copy-cloning/checks/decoders/README.md) returns a state and checks its score.

[A trace inequality for two-copy quantum cloning](problems/two-copy-cloning/paper/transfers.pdf) proves the best known score is optimal for a class of accepted vectors with noncommuting amplitudes. The [amplitude checker](problems/two-copy-cloning/checks/transfers/README.md) can certify every orientation of the output rows for a given input. The unrestricted value remains open.

[Can a given set of channels satisfy the sharp readout bound?](problems/two-copy-cloning/paper/realizations.pdf) The new test decides whether **any** implementation satisfies the required commutations and angles. A [checker](problems/two-copy-cloning/checks/dilation/README.md) verifies rational certificates, including examples where the answer is no. A [separate tool](problems/two-copy-cloning/checks/strategy/README.md) finds the best input state for fixed channels.

The [Pauli word tests](problems/two-copy-cloning/paper/bellwords.pdf) converge to the commuting-operator value $\omega_{\rm c}$. The [rank-one threshold](problems/two-copy-cloning/paper/product.pdf) in the four-setting test is $0.57038075288506\ldots$ in probability units. A [restricted family](problems/two-copy-cloning/paper/shifts.pdf) has a threshold that can be approached only at unbounded input Schmidt rank.

The [address paper](problems/two-copy-cloning/paper/addresses.pdf) gives exact values for four prescribed directions and for two classes with two labels on one mixed test. In the four-projection model, [perfect recovery of one mixed label](problems/two-copy-cloning/paper/private.pdf) from just one private register after acceptance forces the score below $0.5746$. For distributions on at most three questions, the [exact values](problems/two-copy-cloning/paper/faces.pdf) are known. For a [family of nonuniform distributions](problems/two-copy-cloning/paper/cyclic.pdf) the value is also known if each player can read the inserted bit in either mixed question. A [Gram matrix test](problems/two-copy-cloning/paper/faces.pdf#page=7) decides which lists of vectors can share decoders at 01, 10 and 11.

On accepted mixed branches, the [mass of a single Bell failure](problems/two-copy-cloning/paper/failures.pdf) bounds any excess over the cubic score linearly. [One-sided rechecks](problems/two-copy-cloning/paper/oneway.pdf) give the cubic maximum if Alice passing implies Bob passing on both mixed questions. Equality forces the converse. At zero such mass and equality, [both private registers record the two free qubits](problems/two-copy-cloning/paper/records.pdf). [Rechecking the endpoints](problems/two-copy-cloning/paper/retest.pdf) gives a second sharp case by starting with the accepted vectors at 00 and 11. Under [endpoint agreement](problems/two-copy-cloning/paper/trines.pdf), the score is known for all positive symmetric weights and equality determines the possible referee marginals.

In the four-projection formulation, [two conditions on the address measurements](problems/two-copy-cloning/paper/cosines.pdf#page=2) each give the cubic value. One permits two completely free measurements. The other requires every nonzero principal angle between a label and its matching address to be at least $60$ degrees. The [coefficient checks](problems/two-copy-cloning/checks/cosines/README.md) use exact arithmetic.

The cubic strategy is optimal for block permutations. With [both players unrestricted at 10](problems/two-copy-cloning/paper/completion.pdf), only three of four labels on each side at 01 need prescribed positions for the same optimum. The fourth label can mix freely. [Figure 2](problems/two-copy-cloning/paper/completion.pdf#page=3) shows both equality patterns. The [two mixing rules](problems/two-copy-cloning/paper/pairs.pdf#page=2) keep just two labels fixed and permit bounded changes at the others.

Two [larger classes of computational readouts](problems/two-copy-cloning/paper/angles.pdf) have the same value, with a classification of optimal pure states and stability estimates. With [four commuting tested computational bits](problems/two-copy-cloning/paper/qubit.pdf) on each player, two qubits each and unitary responses, the optimum is $0.571538751496186892\ldots$.

For unrestricted strategies, [four permutations and a fixed decoder](problems/two-copy-cloning/paper/permutations.pdf) suffice to approximate the supremum. Clifford responses have a smaller exact value, $0.5722251821\ldots$, even with arbitrary shared states. The [Schmidt spectrum test](problems/two-copy-cloning/paper/schmidt.pdf) rules out two rank-one mixed branches at the cubic score, regardless of their relative weights.

[P17 · Statement](RESEARCH_PLAN.md#p17) · [Illustrated bound](problems/two-copy-cloning/paper/retained.pdf) · [Current bound](problems/two-copy-cloning/paper/orbits.pdf) · [Reproduce the bound](problems/two-copy-cloning/certificate/orbits/README.md) · [Varying the accepted inputs](problems/two-copy-cloning/paper/increments.pdf) · [Parity predictions](problems/two-copy-cloning/paper/parity.pdf) · [Commuting computational bits](problems/two-copy-cloning/paper/readouts.pdf) · [Weights with invariant supports](problems/two-copy-cloning/paper/supportweights.pdf) · [Distinct Schmidt coefficients](problems/two-copy-cloning/paper/levels.pdf) · [Shifted Gram squares](problems/two-copy-cloning/paper/projection.pdf) · [Integer verification](problems/two-copy-cloning/certificate/expanded/README.md) · [A missing power sum](problems/two-copy-cloning/paper/moments.pdf) · [Product inputs](problems/two-copy-cloning/paper/product.pdf) · [Finite shifts](problems/two-copy-cloning/paper/shifts.pdf) · [Bit flips and near-optimal states](problems/two-copy-cloning/paper/angles.pdf) · [Commuting bits](problems/two-copy-cloning/paper/qubit.pdf) · [Signed correction](problems/two-copy-cloning/paper/correction.pdf) · [Two labels](problems/two-copy-cloning/paper/twolabels.pdf) · [Private measurements](problems/two-copy-cloning/paper/private.pdf) · [Address restrictions](problems/two-copy-cloning/paper/addresses.pdf) · [Spectral approximation](problems/two-copy-cloning/paper/spectral.pdf) · [Two assigned directions](problems/two-copy-cloning/paper/directions.pdf) · [Block-diagonal prices](problems/two-copy-cloning/paper/pinching.pdf) · [Regularity of matrix bounds](problems/two-copy-cloning/paper/regularity.pdf) · [Position labels](problems/two-copy-cloning/paper/matching.pdf) · [Local measurement bound](problems/two-copy-cloning/paper/neighborhood.pdf) · [Lean interval](problems/two-copy-cloning/lean/README.md) · [Single failures](problems/two-copy-cloning/paper/failures.pdf) · [Signed matrices](problems/two-copy-cloning/paper/permutations.pdf) · [Three questions](problems/two-copy-cloning/paper/faces.pdf) · [Polynomial matrix bounds](problems/two-copy-cloning/paper/prices.pdf) · [Schmidt spectra](problems/two-copy-cloning/paper/schmidt.pdf) · [Block permutations](problems/two-copy-cloning/paper/blocks.pdf) · [One player fixed](problems/two-copy-cloning/paper/fixed.pdf) · [Variational argument](problems/two-copy-cloning/paper/variational.pdf) · [Clifford responses](problems/two-copy-cloning/paper/clifford.pdf) · [Compatible strategies](problems/two-copy-cloning/paper/compatibility.pdf) · [Exact checks](problems/two-copy-cloning/certificate/README.md)

The [Yang–Mills investigation](problems/yang-mills-existence-mass-gap/research-index.md) compares the full vacuum threshold to the spin-two stress spectrum under explicit charge and reconstruction hypotheses. A closely related bound appears in Liuning Peng's public note of 12 December 2026 (https://gist.github.com/Magicalliuning/ca0892771c57d149035c48c5167474ea). Not independently reviewed. A separate calculation gives [the low levels of a Wilson transfer with one short circle](problems/yang-mills-existence-mass-gap/paper/cyclic-interface.pdf). The finite, strictly positive physical threshold on four-dimensional space remains open.

**Yang–Mills stress criterion, 20 December 2026.** The [consolidated paper](problems/yang-mills-existence-mass-gap/paper/one-triple.pdf) gives a conditional equivalence between a common vacuum gap and a strict decay estimate for one momentum-density three-point function. A second prescription uses a reference pair and one triple at each integer time step. The [status and verification record](problems/yang-mills-existence-mass-gap/audit/paused.md) identifies the open interacting estimate. The Clay problem remains unsolved.

Under local charge and energy bounds, [null pairs in stress transfer support](problems/yang-mills-existence-mass-gap/paper/null-pairs.pdf) identifies the minimum input energy at each spacelike transfer in a gapless phase. It gives a test on one fixed bounded patch. The Wilson rate would have to beat the positive lower edge imposed by the light cone. That strict inequality remains open.

The [thermal comparison](problems/yang-mills-existence-mass-gap/paper/thermal-edges.pdf) rules out a proposed extra power of the mesh at fixed period under the stated matching and charge hypotheses. Small energy differences between excited states can persist there. The period dependence of the normalized measurement remains an open test of the physical gap.

On the specified Wilson construction, [three neighboring times](problems/yang-mills-existence-mass-gap/paper/adjacent-energy.pdf) recover the energy forms of a dense family and distinguish a specified vacuum phase from the periodic average. One bounded positive energy interval contains excitations in every supported phase. Proving that a whole interval immediately above zero is empty remains open. A [fixed event on 44 links](problems/yang-mills-existence-mass-gap/paper/clover-section.pdf) gives a second test under the stated stress tensor hypotheses.

The [light-cone estimate](problems/yang-mills-existence-mass-gap/paper/logarithmic-effects.pdf) gives a quantitative test for gaplessness under local stress and translation assumptions. A [winding-current example](problems/yang-mills-existence-mass-gap/paper/winding-predictions.pdf) separates a slow conditional sampler from a gapped transfer. The [Wilson probe comparison](problems/yang-mills-existence-mass-gap/paper/shrinking-probes.pdf) identifies the threshold seen by each fixed word in the unweighted continuum limit.

[P12 · Statement](RESEARCH_PLAN.md#p12) · [Open estimates](problems/yang-mills-existence-mass-gap/README.md) · [Transfer papers and Lean](problems/yang-mills-existence-mass-gap/transfer/README.md) · [Papers and proofs](problems/yang-mills-existence-mass-gap/research-index.md) · [Reproducibility](problems/yang-mills-existence-mass-gap/audit/README.md) · [Research plan and target index](RESEARCH_PLAN.md) · [Browse the papers](https://nazeeh111.github.io/)

**Seven-qubit qutrit · open · 1 January 2027.** [What is proved and where the search stops](problems/seven-qubit-qutrit/HANDOFF.md) · [Measurement theorem](problems/seven-qubit-qutrit/measurements/measurements.pdf) · [Exact tests for proposed spans](problems/seven-qubit-qutrit/flags/checks/README.md)

The maximum protected dimension is two or three. Every hypothetical code must show repeated pairs of outcomes in every locally rotated stabilizer measurement. An explicit family explains why [three linear cuts](problems/seven-qubit-qutrit/flags/flags.pdf#page=4) can settle smaller spans yet fail on the full space at every degree.

<details>
<summary>Earlier seven-qubit results, papers and verification records</summary>

The [seven-qubit qutrit problem](problems/seven-qubit-qutrit/README.md) remains open. With all 210 Pauli tests the maximum protected dimension is two or three. Omit any one test and the maximum is four. Neither a five-cycle nor a seven-cycle could preserve a full solution, even with independent unitary corrections on all seven qubits. The group of allowed site permutations would have order dividing 144. With five qubits left, statistics at any two of weights three, four and five would determine the input state. Weight four alone suffices on at least 14 of the 21 possible five-qubit sets. With only three left, the entanglement fidelity of qutrit recovery would be below 0.498. A three-dimensional solution of the full problem would have 66 linearly independent error images and could share no nonzero vector with a locally rotated two-dimensional stabilizer subspace. At each site the spin-reversed pairings would span the three alternating forms on the logical space. The 21 single-error cubic vectors would span at least 15 complex dimensions. Any nontrivial product unitary acting by a common phase would have exactly five nonscalar factors. On at least 34 of the 35 four-qubit sets, some Pauli acting on all four sites would have nonscalar compression. No three sites could perform a nontrivial logical projective measurement using only local operations and classical communication. In a pure code the same obstruction would apply to joint measurements on a triple.

A [second paper on Pauli checks](problems/seven-qubit-qutrit/leakage/proximity.pdf) bounds the probability of any fixed joint outcome of two independent commuting checks. With a maximally mixed logical input it would be strictly below $61/62$ for an exact code. The estimate allows arbitrary local axes. [Source archive](problems/seven-qubit-qutrit/leakage/arxiv/proximity.tar.gz) · [Two independent calculations](problems/seven-qubit-qutrit/leakage/README.md#reproduction)

The [error-span paper](problems/seven-qubit-qutrit/extension/extension.pdf) shows that the identity and all 210 tested errors would take the code into a span of at least 124 dimensions. For a pure code the span would fill all 128 dimensions. Every three-dimensional restriction of a four-dimensional solution with one test removed still fails that test. [Source archive](problems/seven-qubit-qutrit/extension/arxiv/extension.tar.gz) · [Exact verification](problems/seven-qubit-qutrit/extension/README.md#reproduction)

The [paper on single-error spectra and local symmetries](problems/seven-qubit-qutrit/axes/axes.pdf) bounds all 22 eigenvalues of the single-error Gram matrix strictly between $0.1$ and $1.87$. For a pure code, any product of one-qubit unitaries that acts by a common phase on the code would act by a common phase everywhere. [Source archive](problems/seven-qubit-qutrit/axes/arxiv/axes.tar.gz) · [Independent checks](problems/seven-qubit-qutrit/axes/README.md)

The [transversal group paper](problems/seven-qubit-qutrit/orders/orders.pdf) treats every product of one-qubit gates preserving the code. In a common set of local bases these products would be commuting Pauli words up to phase. There would be at most eight physical classes and at most four distinct logical actions modulo phase. [Source archive](problems/seven-qubit-qutrit/orders/arxiv/orders.tar.gz) · [Independent checks](problems/seven-qubit-qutrit/orders/README.md)

The [paper on individual codewords](problems/seven-qubit-qutrit/support/support.pdf) shows that every nonzero word would have at least 11 nonzero entries in every product of local orthonormal bases. The bound rises to 16 when the 210 Pauli means vanish. [Source archive](problems/seven-qubit-qutrit/support/arxiv/support.tar.gz) · [Independent checks](problems/seven-qubit-qutrit/support/README.md)

The [Hamming distance paper](problems/seven-qubit-qutrit/separation/separation.pdf) gives a sharp bound of two protected dimensions if even one nonzero word has support of classical minimum distance at least three in some product of local orthonormal bases. [Source archive](problems/seven-qubit-qutrit/separation/arxiv/separation.tar.gz) · [Independent checks](problems/seven-qubit-qutrit/separation/README.md)

The [product probability paper](problems/seven-qubit-qutrit/probability/probability.pdf) bounds the probability of any product outcome on any input by $p<0.167729$. A pure qutrit code would satisfy $p<1/8-10^{-9}$. [Source archive](problems/seven-qubit-qutrit/probability/arxiv/probability.tar.gz) · [Independent checks](problems/seven-qubit-qutrit/probability/README.md)

The [measurement support and stabilizer nullity paper](problems/seven-qubit-qutrit/sparse/sparse.pdf) proves that in a pure code every nonzero input would have at least 19 possible outcomes in any product basis. In a pure code, no single encoded state can be fixed by five independent Pauli checks, even after arbitrary local rotations. [Source archive](problems/seven-qubit-qutrit/sparse/arxiv/sparse.tar.gz) · [Plain-language guide](problems/seven-qubit-qutrit/sparse/README.md)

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

[P14 · Statement](RESEARCH_PLAN.md#p14) · [Paper](problems/seven-qubit-qutrit/paper/qutrit.pdf) · [Exact checks](problems/seven-qubit-qutrit/checks/README.md) · [Lean 4 coverage](problems/seven-qubit-qutrit/lean/README.md) · [LaTeX and certificates](problems/seven-qubit-qutrit/paper/arxiv/qutrit.tar.gz)

[Complementary quantum correlations on a qubit and a qutrit](problems/cqc-2x3/paper/cover.pdf) gives a **computer-assisted proof for every state and every allowed pair of bases**. The two classical mutual informations sum to at most the quantum mutual information. The preprint characterizes equality and bounds the gap from below by an explicit positive fraction of quantum mutual information when both qubit readouts are biased. The earlier bounds below remain available.

[Six-page guide](problems/cqc-2x3/paper/reader.pdf) · [P2 · Theorem and scope](problems/cqc-2x3/README.md) · [Source with certificates](problems/cqc-2x3/paper/arxiv/cover.tar.gz) · [Verification](problems/cqc-2x3/checks/cover/README.md) · [Lean 4 proof map](problems/cqc-2x3/lean/Cover.md)

**P2 in Lean.** A qubit with eigenvalues $3/4$ and $1/4$ has purity $5/8$. The [new theorem](problems/cqc-2x3/lean/Current.md) applies through $6721/10000=0.6721$, including the endpoint, for every rank and choice of complementary bases. It gives a gap of at least $10^{-10}I_Q I_R$ bits. The [illustrated paper](problems/cqc-2x3/paper/coverage.pdf) works out an entangled example with four zero eigenvalues. [Lean statement](problems/cqc-2x3/lean/certificates/current/CQC/CurrentRelease.lean) · [Source and exact checks](problems/cqc-2x3/paper/arxiv/coverage.tar.gz) · [Fourteen bias tests](problems/cqc-2x3/lean/Horizon.md) · [Earlier 734](problems/cqc-2x3/lean/Reach.md) · [599](problems/cqc-2x3/paper/purity.pdf) · [327](problems/cqc-2x3/lean/CheckedRows.md)

**Verification is ongoing.** The unrestricted preprint awaits external peer review. The [integer replay](problems/cqc-2x3/checks/cover/replay-tables/README.md) passed all 1,753 rectangles. The [combined Lean build](https://github.com/nazeeh111/open-physics/actions/runs/53228619986/job/164836116808) verifies both tests on 1,049 distinct rectangles, including the [previous 734](problems/cqc-2x3/lean/Reach.md). For the unrestricted [formal theorem in bits](problems/cqc-2x3/lean/PhysicalReplay.md), [704 rows remain](problems/cqc-2x3/lean/Table.md) in this calculation. Lean also proves the [77 fixed comparisons](problems/cqc-2x3/lean/FixedComparisons.md).

**What do the two measurements miss?** Two rank-two states have identical probabilities in all twelve cells while their quantum mutual informations differ by more than **0.279225257 bit**. The [illustrated paper](problems/cqc-2x3/paper/verification.pdf) finds the full interval for a two-signal preparation and proves a sharp two-thirds bound. [Figures and exact values](problems/cqc-2x3/checks/preparation/README.md) · [Lean proofs](problems/cqc-2x3/lean/Preparation.md) · [Source and checks](problems/cqc-2x3/paper/arxiv/verification.tar.gz) · [Try a change of basis](https://nazeeh111.github.io/research/cqc-2x3/#basis-choice)

The [sharp readout paper](problems/cqc-2x3/paper/readout.pdf) determines how much Bob can learn about the more biased qubit outcome. [Lean proves the exact maximum](problems/cqc-2x3/lean/Readout.md) and constructs a density matrix attaining it. When the two bases on each side are mutually unbiased, the gap in bits is at least $3.64\cdot10^{-14}$ times the product of the two measured mutual informations. This improves the earlier coefficient by a factor of 182. The global application uses the original finite test.

The [qubit measurement paper](problems/cqc-2x3/paper/measurement.pdf) proves that a detector with largest directional second moment $d$ retains at most a fraction $2d/(1+d)$ of the encoded information. [Lean proves both sharp uniform bounds](problems/cqc-2x3/lean/POVM.md). For qubit–qutrit states with a common isolated ray in two conditional matrices, the paper also gives the optimal linear bounds on the complementary correlation gap.

The [three-column paper](problems/cqc-2x3/paper/columns.pdf) shows that if both measurements reveal information, their sum must leave a positive gap. For qubit outcomes scored $\pm1$ with each absolute mean at most $1/5$, [Lean proves](problems/cqc-2x3/lean/Columns.md) a gap of at least $10^{-10}$ times the product of the two measured mutual informations in bits. This earlier paper gives the coefficient $2\cdot10^{-16}$ for unrestricted means.

The [near-equality paper](problems/cqc-2x3/paper/rigidity.pdf) asks what it means for the two observations to account for almost all of the quantum mutual information. It proves an optimal fourth-root distance estimate and gives a sharp analytic bound for aligned marginals. [Source and checks](problems/cqc-2x3/paper/arxiv/rigidity.tar.gz) · [Lean scope](problems/cqc-2x3/lean/Rigidity.md)

The [fixed-table paper](problems/cqc-2x3/paper/fiber.pdf) asks how much the quantum mutual information can vary when all twelve measured probabilities stay the same. Near the uniform tables, every mixed-state rank realizes every gap from 0.0002 to 1.96 bits. [Source and checks](problems/cqc-2x3/paper/arxiv/fiber.tar.gz) · [Lean scope](problems/cqc-2x3/lean/Fiber.md)

The [complementary correlations preprint](problems/cqc-2x3/paper/complementary.pdf) bounds the excess of the two measured mutual informations over the quantum mutual information by strictly less than $1/200$ bit for every qubit–qutrit state. The proposed zero bound holds for a uniform qutrit readout, a qutrit outcome of probability at least $7/10$, and other classes. Any state maximizing a positive excess would have rank six. A [second preprint](problems/cqc-2x3/paper/exclusion.pdf) proves the optimal factor $1+1/\sqrt3$ for the sum of the two readouts of one qutrit ensemble relative to its Holevo information. A [third preprint](problems/cqc-2x3/paper/roots.pdf) proves sharp bounds for two distances and gives a relative entropy correction for noncommuting states. The [conditional-mean bounds](problems/cqc-2x3/paper/signals.pdf) give tests on the two tables. The [mixed moments estimate](problems/cqc-2x3/paper/moments.pdf) proves the zero bound for binary probabilities from $40\%$ to $60\%$ in both settings, at every rank. The [earlier estimate](problems/cqc-2x3/paper/central.pdf) gives twice the gap coefficient from $45\%$ to $55\%$. A [bias threshold](problems/cqc-2x3/paper/biases.pdf) gives a strict gap on every nonproduct state for which the two absolute qubit means sum to at least $6/5$. The revised paper also improves the strict excess bound to **$1/300$ bit for all states**.

The [qutrit marginal tests](problems/cqc-2x3/paper/marginal.pdf) prove the sign for every rank if the qutrit purity is at most $27/80$ or if all six qutrit outcome probabilities differ from $1/3$ by at most $1/75$. Both tests allow arbitrary qubit marginals. A [single nearly uniform measurement](problems/cqc-2x3/paper/balance.pdf) suffices when its three probabilities are within $10^{-6}$ of $1/3$.

The [weighted information bounds](problems/cqc-2x3/paper/hidden.pdf) show that the quantum mutual information is at least $10861/11242$ times the measured sum $M$ at every rank. It is at least $M$ if swapping the qutrit settings gives a sum of at least $29M/40$, or if the third Pauli axis paired with both qutrit settings gives at least $2M/25$.

The [spectral test](problems/cqc-2x3/paper/separation.pdf) covers every rank-two qutrit marginal with larger eigenvalue at least $7/10$, in every orientation. More generally, for eigenvalues $s\ge t\ge u$, it suffices that $3s\ge7t$ and $t\ge10^6u$, or that some qutrit outcome has probability at most $t/10^6$.

A [sharp bound for complex squares](problems/cqc-2x3/paper/square.pdf) gives an entropy test that leaves one qutrit basis free. It certifies positive gaps for two mixed states, of ranks four and six, uniformly over every complementary choice of that basis.

The [qutrit plane theorem](problems/cqc-2x3/paper/twin.pdf) proves the inequality for every qutrit marginal of rank at most two and every orientation of the measured bases. It also covers a positive third eigenvalue at most $2^{-1000}$ times the second.

[Odd trial functions](problems/cqc-2x3/paper/odd.pdf) prove the inequality whenever each binary outcome probability lies between $3/8$ and $5/8$, or one is at least $0.99975$. A third test covers a band where the two absolute means average between $0.478$ and $0.481$ and differ by at most $0.05$. These tests work at every joint rank with no other restrictions on the marginals.

A [fourth-power trace estimate](problems/cqc-2x3/paper/rotation.pdf) proves the sign for a band of qubit marginals at every joint rank, with no restriction on the qutrit. The absolute means of the two qubit measurements must average between $0.400$ and $0.455$ inclusive and differ by at most $0.005$. The remaining Bloch coordinate has magnitude at most $0.002$. Equality in this band holds exactly for product states.

The [binary mixing bound](problems/cqc-2x3/paper/flag.pdf) gives another test for a qutrit split into a plane and its orthogonal line. For fixed measurement bases it proves the inequality for every block diagonal state on more than four fifths of line orientations in Haar measure. The proof also gives a quantitative test with coherence between the two blocks.

A [joint spectral bound](problems/cqc-2x3/paper/tail.pdf) proves the sign at joint rank two with qutrit entropy at least 1.370 bits. At any rank, 1.50 bits suffice if the largest two joint eigenvalues sum to at least 0.96, and 1.55 bits suffice if they sum to at least 0.93.

[Complementary correlations near a pure marginal](problems/cqc-2x3/paper/lift.pdf) proves a sharp leading term when the qutrit approaches a pure state. If $q$ is the smaller qubit eigenvalue and $d$ is one minus the largest qutrit eigenvalue, then $0<d\le3q/10$ suffices for a positive gap at joint rank two. [Four further criteria](problems/cqc-2x3/README.md#near-a-pure-marginal) allow higher ranks.

[P2 · Statement](RESEARCH_PLAN.md#p2) · [Proofs and scope](problems/cqc-2x3/README.md) · [Exact checks](problems/cqc-2x3/checks/README.md) · [Lean 4 coverage](problems/cqc-2x3/lean/README.md) · [LaTeX and certificates](problems/cqc-2x3/paper/arxiv/complementary.tar.gz) · [Uniform bound and certificates](problems/cqc-2x3/paper/arxiv/biases.tar.gz) · [Mixed moments and certificates](problems/cqc-2x3/paper/arxiv/moments.tar.gz) · [Qutrit marginal proofs and checks](problems/cqc-2x3/paper/arxiv/marginal.tar.gz) · [One nearly uniform readout](problems/cqc-2x3/paper/arxiv/balance.tar.gz) · [Weighted information bounds](problems/cqc-2x3/paper/arxiv/hidden.tar.gz) · [Spectral test and examples](problems/cqc-2x3/paper/arxiv/separation.tar.gz) · [Complex squares and certificates](problems/cqc-2x3/paper/arxiv/square.tar.gz) · [Qutrit planes and checks](problems/cqc-2x3/paper/arxiv/twin.tar.gz) · [Odd trials and certificates](problems/cqc-2x3/paper/arxiv/odd.tar.gz) · [Fourth-power bound and certificates](problems/cqc-2x3/paper/arxiv/rotation.tar.gz) · [Binary mixing and orientations](problems/cqc-2x3/paper/arxiv/flag.tar.gz) · [Joint spectral bound](problems/cqc-2x3/paper/arxiv/tail.tar.gz) · [Purification bound](problems/cqc-2x3/paper/arxiv/lift.tar.gz)

## How few rays force a Kochen–Specker contradiction?

In three dimensions, try to mark exactly one ray in every orthogonal triple while never marking a perpendicular pair. The [six-case proof](problems/kochen-specker/UPPER.md) shows why the 31 rays of Conway and Kochen defeat every attempt.

The independent calculation here rules out sets through 25 rays. **The unrestricted minimum remains open between 26 and 31.** The [audit of the provisional bound of 29](problems/kochen-specker/AUDIT.md) separates the checked graphs from the question of whether the search covered every possibility.

[Results and diagram](problems/kochen-specker/README.md) · [Proof through 25](problems/kochen-specker/LOWER.md) · [Reproduce the checks](problems/kochen-specker/RUN.md)

## Research queue

- [P4 · Universal saddle-center birth of cycler families](RESEARCH_PLAN.md#p4)
- [P5 · Subcriticality in reduced rotating convection](RESEARCH_PLAN.md#p5)
- [P6 · Sharp bandwidth bound for inverse wave imaging](RESEARCH_PLAN.md#p6)
- [P8 · Universal qubit frustration-freeness cutoff](RESEARCH_PLAN.md#p8)
- [P9 · Existence of an eleven-qubit code of dimension 33 and distance at least three](RESEARCH_PLAN.md#p9)
- [P10 · Quantum capacity of the symmetric platypus channel](RESEARCH_PLAN.md#p10)
- [P11 · Strong Holevo additivity for qutrit-to-qubit channels](RESEARCH_PLAN.md#p11)
- [P13 · Two-qutrit isoentangled mutually unbiased bases](RESEARCH_PLAN.md#p13)

## External proof review

The public arguments below cover the stated questions. The links distinguish the authors’ claims from checks made here.

- [P1 · Sharp six-basis entropy bound in dimension five](RESEARCH_PLAN.md#p1) · Computer-assisted argument for all states.
- [P7 · Full rank of quantum-walk average mixing](RESEARCH_PLAN.md#p7) · Kernel formula for distance-regular graphs.

### Full-path claim

- [P16 · Rung to Rail — uniform gap of the two-leg spin-½ Heisenberg ladder](RESEARCH_PLAN.md#p16) · The revised theorem covers the whole interval. The finite inputs remain to be checked independently.

## What is here

- `problems/quantum-ruler/` contains the [spatial entanglement instrument](problems/quantum-ruler/README.md), seven preprints, thirteen material studies and the numerical proofs.
- [Quantum magnet](problems/quantum-magnet/README.md) studies passive quantum memory, with [interactive figures](https://nazeeh111.github.io/open-physics/quantum-magnet/), [manuscripts and arXiv sources](problems/quantum-magnet/READING.md), [simulations](problems/quantum-magnet/REPRODUCE.md) and [Lean lemmas](problems/quantum-magnet/formal/README.md).
- [`problems/kelvin/`](problems/kelvin/README.md) holds Kelvin Atlas, the all-frequency comparison, finite-perimeter bounds and reproducible certificates.
- [Saari’s conjecture](problems/saari/README.md) includes the proposed spatial four-body proof, a validated near miss, exact algebraic calculations and Lean 4 theorems.
- [`problems/qubit-capacity/`](problems/qubit-capacity/) covers qubit superactivation, fixed error weights, the exact damping-pair threshold and the remaining solo question.
- `problems/parallel-qsp/` holds the direct factorization study and the [accuracy and measurement tradeoffs](problems/parallel-qsp/tradeoffs/README.md), with optimizers, certificates and Lean proofs.
- `problems/multivariable-qsp/` holds the single-entry synthesis theorem, Lean proof and executable certificates.
- `problems/cqc-2x3/` holds the all-rank complementary correlations proof, earlier papers and executable certificates.
- `problems/battery-locality/` holds the square-root commutator theorem and its verification material.
- `problems/battery-entanglement/` holds the ground-start power bounds, constructions, proofs and reproducible checks.
- `problems/werner-projective/` holds the spherical model, finite witnesses and exact checks for the Werner visibility bounds.
- `problems/seven-qubit-qutrit/` holds the necessary conditions, sharp deletion theorem, exact certificates and formal proofs.
- `problems/two-copy-cloning/` holds the unrestricted bounds, restricted optima, strategies and formal checks.
- `problems/yang-mills-existence-mass-gap/` holds the manuscripts, numerical checks and Lean scope for the Yang–Mills investigation.
- [Kochen–Specker sets](problems/kochen-specker/README.md) include an illustrated 31-ray proof, certified exclusions and exact results for restricted families.
- `RESEARCH_PLAN.md` records the target index and the status of each investigation.

Each claim is tied to a paper, a script or a certificate. The problem README states what remains open.

## Repository layout

Each investigation lives in its own directory under `problems/`, named for the question it addresses.

- `RESEARCH_PLAN.md` records the target index and the status of each investigation.
- `problems/<id>/` holds one investigation and its reproduction material.
