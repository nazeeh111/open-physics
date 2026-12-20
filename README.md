# Open Physics

Public research notes on physics, with the papers, calculations and checks behind each stated result.

The [quantum charging preprint](problems/battery-locality/paper/locality.pdf) proves $F(k)=\Theta(\sqrt{k})$ for battery terms on at most $k$ sites. The upper bound allows arbitrary finite auxiliaries and uses the operator norm of the whole charger. A variation on Mathew’s complete graph attains $\sqrt{k+1}$ for every $k\ge2$. The optimal constant remains open.

[P3 · Statement](RESEARCH_PLAN.md#p3) · [Proof and checks](problems/battery-locality/README.md) · [Lean 4 proof](problems/battery-locality/lean/README.md) · [LaTeX source](problems/battery-locality/paper/arxiv/locality.tar.gz) · [Prior work](problems/battery-locality/PRIOR.md)

The [Werner-state model](problems/werner-projective/paper/band.pdf) and [conditional sign estimate](problems/werner-projective/paper/gain.pdf) give $0.69198527604950<v_c<0.6923157$ for single-copy projective measurements. **The case $v=0.692$ remains open.** A violation needs at least nine distinct measurement axes per party and at least six distinct nonzero magnitudes of cross inner products. The upper endpoint uses Pokutta’s dyadic searches and the [transport proof](problems/werner-projective/paper/transport.pdf). Finite examples violate at $0.692317$ and $0.692316$. [Upper bound and data](problems/werner-projective/paper/arxiv/gain.tar.gz) · [Checks](problems/werner-projective/gain/README.md)

The new lower bound uses one direction randomization on 47 latitudes and a change in the probabilities of the response pairs. Three Gaussian steps give a full-sphere local model at $0.691985276049$. The paper also bounds the best guarantee from these matched pairs with separate latitude laws. [Source and data](problems/werner-projective/paper/arxiv/band.tar.gz) · [Two exact checks](problems/werner-projective/band/README.md)

The [first moments paper](problems/werner-projective/paper/stationary.pdf) restricts a potential maximizer of one degree-eleven Bell functional. A score of $0.692$ or higher at the maximum would require $0.004<s<0.1$, where $s$ measures the loss of the first moment from the hemisphere value. [Source and data](problems/werner-projective/paper/arxiv/stationary.tar.gz) · [Checks](problems/werner-projective/stationary/README.md)

The [eight-axis model](problems/werner-projective/paper/weight.pdf) gives locality through $0.692007$ if either party uses at most eight axes. A separate model works through $0.6920135$ for seven axes and for the specified pairs in sparse tests. At $173/250$ a violation requires [coefficient rank at least six](problems/werner-projective/paper/rank.pdf) and absolute entry sum greater than $3.21879$ times the sign maximum. [Source](problems/werner-projective/paper/arxiv/weight.tar.gz) · [Checks](problems/werner-projective/weight/README.md)

For every nonzero coefficient matrix of rank at most five the sign maximum exceeds $0.692004$ times the three-dimensional vector maximum. [Source](problems/werner-projective/paper/arxiv/rank.tar.gz) · [Independent calculations](problems/werner-projective/rank/README.md)

The [sectoral harmonics paper](problems/werner-projective/paper/sectoral.pdf) shows that a local model at $173/250$ would require opposing third angular moments on more than $36.7892\%$ of its draws, simultaneously for all poles specified in Theorem 1.1. The finite version gives more than one third on a menu of 1,024 axes per party. [Source and data](problems/werner-projective/paper/arxiv/sectoral.tar.gz) · [Exact checks](problems/werner-projective/sectoral/README.md)

The [cubic paper](problems/werner-projective/paper/cubic.pdf) determines the optimal continuous odd cubic test. Its ratio is between $1.4288971157891$ and $1.4288971157893$. It also proves a necessary condition on third angular moments at $173/250$, with a finite version on $1024$ axes per side. [Source](problems/werner-projective/paper/arxiv/cubic.tar.gz) · [Exact checks](problems/werner-projective/cubic/README.md)

The [symmetry paper](problems/werner-projective/paper/symmetry.pdf) shows that some hidden variables in any jointly measurable model at $173/250$ would need asymmetric low-degree responses on both sides. It also gives a finite analogue. [Source](problems/werner-projective/paper/arxiv/symmetry.tar.gz) · [Two exact checks](problems/werner-projective/symmetry/README.md)

The [five-column companion](problems/werner-projective/paper/five.pdf) proves the sharp ratio $\sqrt2$ for any number of rows, in every real dimension at least two. This gives Werner locality up to $1/\sqrt2$ with five lines on one side. [Source](problems/werner-projective/paper/arxiv/five.tar.gz) · [Exact checks](problems/werner-projective/five/README.md)

[P15 · Statement](RESEARCH_PLAN.md#p15) · [Proof and checks](problems/werner-projective/README.md) · [Source and data](problems/werner-projective/paper/arxiv/werner.tar.gz) · [Earlier bounds and replay scope](problems/werner-projective/PRIOR.md)

The [two-copy quantum cloning game](problems/two-copy-cloning/README.md) remains open. The best strategy found scores $0.5748151562\ldots$. [A correction using signed residuals](problems/two-copy-cloning/paper/correction.pdf) proves $\omega_2<0.574891572$ for arbitrary coupled responses, leaving a gap below $0.000076416$. The [address paper](problems/two-copy-cloning/paper/addresses.pdf) gives exact values for four prescribed directions and for two classes with two labels on one mixed test. In the four-projection model, [perfect recovery of one mixed label](problems/two-copy-cloning/paper/private.pdf) from just one private register after acceptance forces the score below $0.5746$. For distributions on at most three questions, the [exact values](problems/two-copy-cloning/paper/faces.pdf) are known. For a [family of nonuniform distributions](problems/two-copy-cloning/paper/cyclic.pdf) the value is also known if each player can read the inserted bit in either mixed question. A [Gram matrix test](problems/two-copy-cloning/paper/faces.pdf#page=7) decides which lists of vectors can share decoders at 01, 10 and 11. On accepted mixed branches, the [mass of a single Bell failure](problems/two-copy-cloning/paper/failures.pdf) bounds any excess over the cubic score linearly. At zero such mass and equality, [both private registers record the two free qubits](problems/two-copy-cloning/paper/records.pdf). [Rechecking the endpoints](problems/two-copy-cloning/paper/retest.pdf) gives a second sharp case by starting with the accepted vectors at 00 and 11. Under [endpoint agreement](problems/two-copy-cloning/paper/trines.pdf), the score is known for all positive symmetric weights and equality determines the possible referee marginals. The cubic strategy is optimal for block permutations. For unrestricted strategies, [four permutations and a fixed decoder](problems/two-copy-cloning/paper/permutations.pdf) suffice to approximate the supremum. Clifford responses have a smaller exact value, $0.5722251821\ldots$, even with arbitrary shared states. The [Schmidt spectrum test](problems/two-copy-cloning/paper/schmidt.pdf) rules out two rank-one mixed branches at the cubic score, regardless of their relative weights.

[P17 · Statement](RESEARCH_PLAN.md#p17) · [Signed correction](problems/two-copy-cloning/paper/correction.pdf) · [Integer verification](problems/two-copy-cloning/certificate/extended/README.md) · [Two labels](problems/two-copy-cloning/paper/twolabels.pdf) · [Private measurements](problems/two-copy-cloning/paper/private.pdf) · [Address restrictions](problems/two-copy-cloning/paper/addresses.pdf) · [Spectral approximation](problems/two-copy-cloning/paper/spectral.pdf) · [Two assigned directions](problems/two-copy-cloning/paper/directions.pdf) · [Block-diagonal prices](problems/two-copy-cloning/paper/pinching.pdf) · [Regularity of matrix bounds](problems/two-copy-cloning/paper/regularity.pdf) · [Position labels](problems/two-copy-cloning/paper/matching.pdf) · [Local measurement bound](problems/two-copy-cloning/paper/neighborhood.pdf) · [Lean interval](problems/two-copy-cloning/lean/README.md) · [Single failures](problems/two-copy-cloning/paper/failures.pdf) · [Signed matrices](problems/two-copy-cloning/paper/permutations.pdf) · [Three questions](problems/two-copy-cloning/paper/faces.pdf) · [Polynomial matrix bounds](problems/two-copy-cloning/paper/prices.pdf) · [Schmidt spectra](problems/two-copy-cloning/paper/schmidt.pdf) · [Block permutations](problems/two-copy-cloning/paper/blocks.pdf) · [One player fixed](problems/two-copy-cloning/paper/fixed.pdf) · [Variational argument](problems/two-copy-cloning/paper/variational.pdf) · [Clifford responses](problems/two-copy-cloning/paper/clifford.pdf) · [Compatible strategies](problems/two-copy-cloning/paper/compatibility.pdf) · [Exact checks](problems/two-copy-cloning/certificate/README.md)

The [Yang–Mills investigation](problems/yang-mills-existence-mass-gap/research-index.md) compares the full vacuum threshold to the spin-two stress spectrum under explicit charge and reconstruction hypotheses. A closely related bound appears in Liuning Peng's public note of 12 December 2026 (https://gist.github.com/Magicalliuning/ca0892771c57d149035c48c5167474ea). Not independently reviewed. A separate calculation gives [the low levels of a Wilson transfer with one short circle](problems/yang-mills-existence-mass-gap/paper/cyclic-interface.pdf). The finite, strictly positive physical threshold on four-dimensional space remains open.

**Yang–Mills investigation paused, 20 December 2026 UTC.** The [consolidated paper](problems/yang-mills-existence-mass-gap/paper/one-triple.pdf) gives a conditional equivalence between a common vacuum gap and a strict decay estimate for one momentum-density three-point function. A second prescription uses a reference pair and one triple at each integer time step. The [status and verification record](problems/yang-mills-existence-mass-gap/audit/paused.md) identifies the open interacting estimate. The Clay problem remains unsolved.

Under local charge and energy bounds, [null pairs in stress transfer support](problems/yang-mills-existence-mass-gap/paper/null-pairs.pdf) identifies the minimum input energy at each spacelike transfer in a gapless phase. It gives a test on one fixed bounded patch. The Wilson rate would have to beat the positive lower edge imposed by the light cone. That strict inequality remains open.

The [thermal comparison](problems/yang-mills-existence-mass-gap/paper/thermal-edges.pdf) rules out a proposed extra power of the mesh at fixed period under the stated matching and charge hypotheses. Small energy differences between excited states can persist there. The period dependence of the normalized measurement remains an open test of the physical gap.

On the specified Wilson construction, [three neighboring times](problems/yang-mills-existence-mass-gap/paper/adjacent-energy.pdf) recover the energy forms of a dense family and distinguish a specified vacuum phase from the periodic average. One bounded positive energy interval contains excitations in every supported phase. Proving that a whole interval immediately above zero is empty remains open. A [fixed event on 44 links](problems/yang-mills-existence-mass-gap/paper/clover-section.pdf) gives a second test under the stated stress tensor hypotheses.

The [light-cone estimate](problems/yang-mills-existence-mass-gap/paper/logarithmic-effects.pdf) gives a quantitative test for gaplessness under local stress and translation assumptions. A [winding-current example](problems/yang-mills-existence-mass-gap/paper/winding-predictions.pdf) separates a slow conditional sampler from a gapped transfer. The [Wilson probe comparison](problems/yang-mills-existence-mass-gap/paper/shrinking-probes.pdf) identifies the threshold seen by each fixed word in the unweighted continuum limit.

[P12 · Statement](RESEARCH_PLAN.md#p12) · [Open estimates](problems/yang-mills-existence-mass-gap/README.md) · [Papers and proofs](problems/yang-mills-existence-mass-gap/research-index.md) · [Reproducibility](problems/yang-mills-existence-mass-gap/audit/README.md) · [Research plan and target index](RESEARCH_PLAN.md) · [Browse the papers](https://nazeeh111.github.io/)

The [seven-qubit qutrit problem](problems/seven-qubit-qutrit/README.md) remains open. With all 210 Pauli tests the maximum protected dimension is two or three. Omit any one test and the maximum is four. Neither a five-cycle nor a seven-cycle could preserve a full solution, even with independent unitary corrections on all seven qubits. The group of allowed site permutations would have order dividing 144. With five qubits left, statistics at any two of weights three, four and five would determine the input state. With only three left, the entanglement fidelity of qutrit recovery would be below 0.498. A three-dimensional solution of the full problem would have 66 linearly independent error images and could share no nonzero vector with a locally rotated two-dimensional stabilizer subspace. At each site the spin-reversed pairings would span the three alternating forms on the logical space. On at least 34 of the 35 four-qubit sets, some Pauli acting on all four sites would have nonscalar compression. No three sites could perform a nontrivial logical projective measurement using only local operations and classical communication. In a pure code the same obstruction would apply to joint measurements on a triple.

[P14 · Statement](RESEARCH_PLAN.md#p14) · [Paper](problems/seven-qubit-qutrit/paper/qutrit.pdf) · [Exact checks](problems/seven-qubit-qutrit/checks/README.md) · [Lean 4 coverage](problems/seven-qubit-qutrit/lean/README.md) · [LaTeX and certificates](problems/seven-qubit-qutrit/paper/arxiv/qutrit.tar.gz)

The [complementary correlations preprint](problems/cqc-2x3/paper/complementary.pdf) bounds the excess of the two measured mutual informations over the quantum mutual information by strictly less than $1/200$ bit for every qubit–qutrit state. The proposed zero bound holds for a uniform qutrit readout, a qutrit outcome of probability at least $7/10$, and other classes. Any state maximizing a positive excess would have rank six. A [second preprint](problems/cqc-2x3/paper/exclusion.pdf) proves the optimal factor $1+1/\sqrt3$ for the sum of the two readouts of one qutrit ensemble relative to its Holevo information. A [third preprint](problems/cqc-2x3/paper/roots.pdf) proves sharp bounds for two distances and gives a relative entropy correction for noncommuting states. The [conditional-mean bounds](problems/cqc-2x3/paper/signals.pdf) give tests on the two tables. The [mixed moments estimate](problems/cqc-2x3/paper/moments.pdf) proves the zero bound for binary probabilities from $40\%$ to $60\%$ in both settings, at every rank. The [earlier estimate](problems/cqc-2x3/paper/central.pdf) gives twice the gap coefficient from $45\%$ to $55\%$. A [bias threshold](problems/cqc-2x3/paper/biases.pdf) gives a strict gap on every nonproduct state for which the two absolute qubit means sum to at least $6/5$. The revised paper also improves the strict excess bound to **$1/300$ bit for all states**.

The [qutrit marginal tests](problems/cqc-2x3/paper/marginal.pdf) prove the sign for every rank if the qutrit purity is at most $27/80$ or if all six qutrit outcome probabilities differ from $1/3$ by at most $1/75$. Both tests allow arbitrary qubit marginals. A [single nearly uniform measurement](problems/cqc-2x3/paper/balance.pdf) suffices when its three probabilities are within $10^{-6}$ of $1/3$.

The [weighted information bounds](problems/cqc-2x3/paper/hidden.pdf) show that the quantum mutual information is at least $10861/11242$ times the measured sum $M$ at every rank. It is at least $M$ if swapping the qutrit settings gives a sum of at least $29M/40$, or if the third Pauli axis paired with both qutrit settings gives at least $2M/25$. The general inequality remains open.

The [spectral test](problems/cqc-2x3/paper/separation.pdf) covers every rank-two qutrit marginal with larger eigenvalue at least $7/10$, in every orientation. More generally, for eigenvalues $s\ge t\ge u$, it suffices that $3s\ge7t$ and $t\ge10^6u$, or that some qutrit outcome has probability at most $t/10^6$.

A [sharp bound for complex squares](problems/cqc-2x3/paper/square.pdf) gives an entropy test that leaves one qutrit basis free. It certifies positive gaps for two mixed states, of ranks four and six, uniformly over every complementary choice of that basis.

The [qutrit plane theorem](problems/cqc-2x3/paper/twin.pdf) proves the inequality for every qutrit marginal of rank at most two and every orientation of the measured bases. It also covers a positive third eigenvalue at most $2^{-1000}$ times the second. The general rank-three case remains open.

[Odd trial functions](problems/cqc-2x3/paper/odd.pdf) prove the inequality whenever each binary outcome probability lies between $3/8$ and $5/8$, or one is at least $0.99975$. A third test covers a band where the two absolute means average between $0.478$ and $0.481$ and differ by at most $0.05$. These tests work at every joint rank with no other restrictions on the marginals.

A [fourth-power trace estimate](problems/cqc-2x3/paper/rotation.pdf) proves the sign for a band of qubit marginals at every joint rank, with no restriction on the qutrit. The absolute means of the two qubit measurements must average between $0.400$ and $0.455$ inclusive and differ by at most $0.005$. The remaining Bloch coordinate has magnitude at most $0.002$. Equality in this band holds exactly for product states.

The [binary mixing bound](problems/cqc-2x3/paper/flag.pdf) gives another test for a qutrit split into a plane and its orthogonal line. For fixed measurement bases it proves the inequality for every block diagonal state on more than four fifths of line orientations in Haar measure. The proof also gives a quantitative test with coherence between the two blocks.

A [joint spectral bound](problems/cqc-2x3/paper/tail.pdf) proves the sign at joint rank two with qutrit entropy at least 1.370 bits. At any rank, 1.50 bits suffice if the largest two joint eigenvalues sum to at least 0.96, and 1.55 bits suffice if they sum to at least 0.93.

[Complementary correlations near a pure marginal](problems/cqc-2x3/paper/lift.pdf) proves a sharp leading term when the qutrit approaches a pure state. If $q$ is the smaller qubit eigenvalue and $d$ is one minus the largest qutrit eigenvalue, then $0<d\le3q/10$ suffices for a positive gap at joint rank two. [Four further criteria](problems/cqc-2x3/README.md#near-a-pure-marginal) allow higher ranks. The general inequality remains open.

[P2 · Statement](RESEARCH_PLAN.md#p2) · [Proofs and scope](problems/cqc-2x3/README.md) · [Exact checks](problems/cqc-2x3/checks/README.md) · [Lean 4 coverage](problems/cqc-2x3/lean/README.md) · [LaTeX and certificates](problems/cqc-2x3/paper/arxiv/complementary.tar.gz) · [Uniform bound and certificates](problems/cqc-2x3/paper/arxiv/biases.tar.gz) · [Mixed moments and certificates](problems/cqc-2x3/paper/arxiv/moments.tar.gz) · [Qutrit marginal proofs and checks](problems/cqc-2x3/paper/arxiv/marginal.tar.gz) · [One nearly uniform readout](problems/cqc-2x3/paper/arxiv/balance.tar.gz) · [Weighted information bounds](problems/cqc-2x3/paper/arxiv/hidden.tar.gz) · [Spectral test and examples](problems/cqc-2x3/paper/arxiv/separation.tar.gz) · [Complex squares and certificates](problems/cqc-2x3/paper/arxiv/square.tar.gz) · [Qutrit planes and checks](problems/cqc-2x3/paper/arxiv/twin.tar.gz) · [Odd trials and certificates](problems/cqc-2x3/paper/arxiv/odd.tar.gz) · [Fourth-power bound and certificates](problems/cqc-2x3/paper/arxiv/rotation.tar.gz) · [Binary mixing and orientations](problems/cqc-2x3/paper/arxiv/flag.tar.gz) · [Joint spectral bound](problems/cqc-2x3/paper/arxiv/tail.tar.gz) · [Purification bound](problems/cqc-2x3/paper/arxiv/lift.tar.gz)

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

- `problems/battery-locality/` holds the square-root commutator theorem and its verification material.
- `problems/werner-projective/` holds the spherical model, finite witnesses and exact checks for the Werner visibility bounds.
- `problems/seven-qubit-qutrit/` holds the necessary conditions, sharp deletion theorem, exact certificates and formal proofs.
- `problems/two-copy-cloning/` holds the unrestricted bounds, restricted optima, strategies and formal checks.
- `problems/yang-mills-existence-mass-gap/` holds the manuscripts, numerical checks and Lean scope for the Yang–Mills investigation.
- `RESEARCH_PLAN.md` records the target index and the status of each investigation.

Each claim is tied to a paper, a script or a certificate. The problem README states what remains open.

## Repository layout

Each investigation lives in its own directory under `problems/`, named for the question it addresses.

- `RESEARCH_PLAN.md` records the target index and the status of each investigation.
- `problems/<id>/` holds one investigation and its reproduction material.
