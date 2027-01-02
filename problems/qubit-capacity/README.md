# Can two zero-capacity qubit channels transmit together?

[Main paper](paper/capacity.pdf) · [Solo lower bound](transition/README.md) · [Flagged channels](flags/README.md) · [LaTeX source](paper/capacity.tex) · [Download source archive](paper/capacity-source.tar.gz) · [Lean theorem](checks/goel/Threshold.lean) · [Exact checks](checks/README.md) · [Literature audit](PRIOR.md)

A sender has two noisy links. Each accepts one qubit and returns one qubit. Could using the links together transmit unknown quantum states at a positive rate when neither link can do so alone?

**The existence question remains open.** This project proves an exact threshold for a fixed pair and isolates the extra statement that would make it a superactivation example.

[![The depolarizing link alone transmits at 22.14489 percent total Pauli error. At 24.365 percent transmission is proved with half damping and the solo sign is open. Both vanish at 25 percent.](transition/threshold.png)](transition/README.md)

## The solo channel transmits at 22.14489% total Pauli error

[Read the 22-page proof](transition/main.pdf) · [Reproduce both tests](transition/README.md) · [Full interval certificate](checks/strip/README.md)

The first error probability with zero unassisted quantum capacity satisfies **$0.2214489 < q_* \le 0.25$**. Four observables on three qubits supply a transition. A second calculation uses a spin sector of a much larger block. The two proofs meet at the same exponent $0.00886863$.

The result improves [Osman's lower bound](checks/osman/README.md) by about $7.68\times10^{-7}$ in total error probability. It leaves the sign at $0.24365$ open.

## Two channels that rule out every stabilizer basis

[All-length entropy bound](biased/main.pdf) · [The two exact tests](biased/README.md) · [Coding theorem](graph/main.pdf) · [Strong converse and checks](graph/README.md)

The following Pauli laws lie outside the antidegradable set. Their probabilities are ordered as $I,X,Y,Z$.

| Law | Pauli probabilities | Upper bound on coherent information |
|---|---|---|
| One absent Pauli error | $(20199,2,0,19799)/40000$ | $-(3/800000)^n S(\rho)$ |
| All four probabilities positive | $(275137475,49,1,274862475)/550000000$ | $-(1/440000000)^n S(\rho)$ |

The bounds hold at **every block length** $n$ for any input $\rho$ diagonal in the joint eigenbasis of a maximal family of commuting Pauli operators. The basis may entangle all $n$ qubits and the distribution may be arbitrary. Every mixed input in this class gives strictly negative coherent information.

A second paper shows that codes built from any subset of one such basis have exactly the stabilizer capacity on every memoryless Pauli channel. Above this rate their Bell fidelity decays exponentially, even with an unrestricted decoder. For both laws in the table this applies at **every positive rate**.

Either channel would settle the existence question if the zero-capacity proof extended to arbitrary inputs. A reliable isometric code of growing dimension $D$ would need to occupy at least $D^{2-o(1)}$ vectors in every stabilizer basis. The two **unrestricted** capacity signs remain open.

## Can one input certify quantum capacity?

[Read the 23-page paper](occupancy/main.pdf) · [Receiver test and checks](occupancy/README.md) · [Restrictions on one codeword](letters/README.md)

Yes. Choose a subspace on the receiver’s $n$ outputs that holds a logical qubit protected against the known loss of any one site. Other degrees of freedom may be arbitrary. If **one input** reaches it with probability above $1-1/(8n)$, the paper constructs an encoder and decoder for an unknown qubit. Every positive-capacity channel passes this test at some length. No communication is conditioned on the test succeeding.

There is a second form of the criterion. If the subspace tolerates losing a fixed positive fraction of the outputs, even a subexponentially small hit probability along an unbounded sequence proves positive capacity. At **24.365% total Pauli error**, the paper excludes every fraction above **1.27%**. Smaller positive fractions remain the unresolved case.

The same method tests one-way entanglement distillation by a rank-one measurement on the sender’s side and a subspace on the receiver’s side. At the cloning point, a swap between two equal receivers rules out one proposed approach to proving positive capacity for all cleaner depolarizing channels.

## The joint threshold in one equation

Let $D_q$ apply a uniformly chosen nonidentity Pauli with total probability $q$. Let $A$ lose an excitation with probability one half. For independent, memoryless uses without feedback, preshared entanglement or a classical side channel, and $0\le q\le 3/4$,

$$
Q(D_q\otimes A)>0 \quad\Longleftrightarrow\quad q<\tfrac14,
\qquad Q(A)=0.
$$

[Lean checks both directions](checks/goel/Threshold.lean) using the operational coding theorem in [Goel's pinned development](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/tree/dabaf9e2cb3fa1b5e209040a2ade4c75758ed8b5). The proof transports the physical Kraus matrices through the two- and six-pair tests. The test length bounds the size of a witness. Reliable communication can require much longer codes.

The main paper predates the new solo lower bound. Its [original chart](paper/threshold-map.png) marks Goel's three-use certificate. The updated chart above links to the many-repetition proof.

At $q=4873/20000$ the exact excess $2R-1$ in Goel's transition test is positive in two separate constructions.

| Damping uses | Exact excess | What is transmitted on the damping inputs |
|---|---:|---|
| 2 | $36723383/11307150000000$ | One qubit, encoded by $\lvert01\rangle,\lvert10\rangle$ |
| 6 | $2238629/401270000$ | Two independent registers of dimensions two and four |

Both constructions use a single active depolarizing input. The other depolarizing inputs can be fixed. To make this pair a superactivation example, the missing result is **$Q(D_{4873/20000})=0$**.

## Reproduce the sign

From the repository root with Python 3.11 or newer, run

```sh
python3 -B problems/qubit-capacity/checks/rails.py
```

This reconstructs the matrices, checks both Sylvester equations exactly and tests the boundary and negative controls. Look for the two fractions above and `All sparse equations and negative controls passed.`

[Run all 18 finite checks](checks/README.md) · [Rebuild the operational proof](checks/goel/README.md) · [Check the local Lean library](lean/README.md)

## What a resolution would take

A channel is **antidegradable** if the environment can reproduce the receiver's output. Two such channels still have this property when combined. A qubit channel outside that set always has positive joint capacity with $A$. The [qubit proof](paper/partner.tex) gives a six-damping test, building on the partner principle stated by Mergen and the Fisher comparison of Iyer and collaborators.

Consequently any one of the following would suffice for a **yes** answer.

- A zero-capacity qubit channel outside the antidegradable set.
- A strictly positive rational Pauli distribution whose channel has zero capacity and whose largest square root exceeds the sum of the other three.
- A two-qubit state with no symmetric extension on the receiver, yet zero one-way distillable entanglement toward that receiver.

A **no** answer requires ruling out the entire class. Even proving positive solo capacity for every depolarizing channel below one quarter would leave the other Pauli distributions.

## When a third output level changes the answer

A separate loss flag lets us ask two questions with exact answers. How much loss rules out communication with every antidegradable helper? How much lets the environment reproduce the receiver? For a depolarized qubit with $t=4/5$ the cutoffs are **$13/48$ and $2/7$**, respectively. Between them even private transmission vanishes with those helpers, yet the channel admits no second equal receiver.

[Read the 18-page companion paper](flags/thresholds.pdf) · [See the two curves and reproduce the cutoffs](flags/README.md)

The proof also gives a closed formula after arbitrary Pauli noise and a one-variable test for any finite flagged mixture of depolarizing channels. The visible flag makes the output three-dimensional in the qubit example. The original pair has only two levels at each output.

## Four routes through the main paper

| Question | Result and scope |
|---|---|
| [What could certify zero at every length?](paper/powers.tex) | Tests using binary signal overlaps and a receiver-only matrix norm. A [second characterization](paper/dimension.tex) relates polynomial decay of Bell fidelity to a critical conditional Rényi entropy. |
| [Can the random error count be fixed?](paper/partition-sharp.tex) | Yes. The discrepancy is at most $4\sqrt n$ nats uniformly. For fixed $q$ away from the endpoints and $3/4$, the sharp leading coefficient in bits is $\lvert\log_2(3(1-q)/q)\rvert\sqrt{q(1-q)/(2\pi)}$. |
| [Which symmetric codes can help?](paper/large-spin.tex) | At the proposed noise, every fully symmetric block of size at least two admits two equal receiver marginals. [Spin zero](paper/invariant.tex) behaves differently. The distance of the restricted channel from the antidegradable set tends to its maximum. |
| [How complicated must a witness be?](paper/degree.tex) | At the target, no observable involving only Pauli terms on four or fewer sites can violate the quadratic test at any length. [Degree five](paper/degree-finite.tex) is where the uniform partial-transpose certificate fails. This alone gives no physical witness. |

The [spin-zero reduction](paper/partitions.tex) leads to a particularly concrete remaining problem. At sizes $60000j$, the channel is specified by the four-row partition $j(45381,4873,4873,4873)$. Decide whether the maximum coherent information over normalized spin-zero projectors is sublinear in $j$. A [rank-two construction](paper/ranktwo.tex) gives a positive constant for every $j$. A positive rate needs linear growth.

## Why the all-length question is difficult

A rule for sharing measurement outcomes can depend on the sender’s encoding. At the proposed noise a single rule for sharing **all** inputs between two receivers fails from 85 sites onward, even if the receivers only make separate measurements. The question about a rule chosen for **each** encoded qubit is still open.

| Approach | Result | Proof and checks |
|---|---|---|
| Separate measurements | The worst error over all lengths and isometric qubit encodings, with the sharing rule optimized for each code, has a gap. It is below $0.11$ at zero capacity and exactly $(1-1/\sqrt{2})/2$ at positive capacity. | [Sharing noisy qubits](geometric/README.md) · [PDF](geometric/main.pdf) |
| Symmetric extensions | The quadratic test uses a matrix and an input vector. Allowing correlated substitutes that pass the symmetric-extension tests can violate the inequality even with exponentially many copies and positive partial transpose across every cut. This leaves the physical product test undecided. | [Limits of extensions](extensions/README.md) · [PDF](extensions/main.pdf) |
| Repeated signals | One pair of weights must work for all blocks in the zero-capacity overlap test. For fixed signals a matrix test on a circle handles all repetitions, including noncommuting costs. | [Universal weights](weights/README.md) · [PDF](weights/main.pdf) |
| Nearly dephasing noise | The first positive block can require order $1/q$ uses for small bit-flip probability $q$, even when the only nonidentity errors are $X$ and $Z$. Here $q$ counts flips alone. | [Missing Pauli error](singular/README.md) · [PDF](singular/main.pdf) |
| Reverse hypercontractivity | At the proposed noise a physical input gives probability $0.64873$ for an effect that the uncorrected estimate puts above $0.66$. A determinant formula locates the discontinuity at order zero and gives a replacement bound. | [Crossing zero](crossing/README.md) · [PDF](crossing/main.pdf) |

## Further tests of the solo channel

A useful test must say which inputs or measurements it covers. These companion papers separate the restrictions and link to their own proof checks.

| Question | Answer | Paper |
|---|---|---|
| Does entanglement across many outputs imply transmission? | No. At one quarter total error the capacity is zero, yet a noisy W state remains a fixed distance from mixtures of products on groups of sublinear size. The proof locates the sharp noise threshold for this input. | [Collective spins](fluctuations/README.md) · [PDF](fluctuations/main.pdf) |
| Can most random stabilizer codes transmit at the proposed noise? | At 60,000 sites encoding 9,000 qubits, all but at most a $2^{-10}$ fraction of check spaces allow 8,192 equal receiver marginals. The paper also gives finite-length expansions for stabilizer transmission to either output in specified noise ranges. | [Random codes](random/README.md) · [PDF](random/main.pdf) |
| Can a single symmetric codeword prevent reliable transmission? | Yes. At the proposed noise it limits Bell fidelity to below $0.915332$ at every length from two onward. The second vector and recovery may be arbitrary. | [One codeword](letters/README.md) · [PDF](letters/main.pdf) |
| Which observables approximate a reliable decoder? | With exponentially small Bell error, every sublinear Pauli degree captures exponentially little of a decoded traceless unitary in the norm weighted by the receiver state. | [Pauli degree](modular/README.md) · [PDF](modular/main.pdf) |
| How many positions can a transition start from? | For every fixed number of product-basis strings, the tilted moment inequality has a sharp threshold. At the proposed noise there are also positive exponents for bounded excitation counts and bounded-depth, bounded-arity preparations. | [Sparse inputs](sparse/README.md) · [PDF](sparse/main.pdf) |
| What can a small number of failed range tests hold? | For a full-Choi-rank qubit channel, at most $k$ defects in every outcome permit at most $k$ exact qubits. Equality localizes them. A mean bound is a separate question. | [Defect counts](defects/README.md) · [PDF](defects/main.pdf) |
| At zero capacity, how close can a mixed input come to zero coherent information? | After dividing by the probability outside the leading input eigenvector, the smallest deficit has exact exponential rate $-\tfrac12\log(1-t^2)$ at Bloch multiplier $t$. A companion spectral bound needs no capacity hypothesis. | [Smallest deficit](onset/README.md) · [PDF](onset/main.pdf) |
| How much entanglement must the sender prepare? | At the proposed noise, exponentially small Bell error forces entanglement proportional to block length across a random cut on average. This applies to every logical letter and any pure ensemble of its encoding. | [Random cuts](entanglement/README.md) · [PDF](entanglement/main.pdf) |
| Which qubit channels admit uniformly bounded sums of squares for the quadratic criterion? | Exactly the antidegradable channels, with cost measured against independent copies of a single positive test. This class of proofs has a sharp boundary. Its failure alone cannot certify transmission. | [Cost of squares](squares/README.md) · [PDF](squares/main.pdf) |
| Can one typical Young diagram describe the entropy problem? | For a squared partial transpose the left limit, value and right limit at entropy order one are all different. A determinant test controls arbitrary subspaces, including atypical ones. | [Three entropy rates](spectrum/README.md) · [PDF](spectrum/main.pdf) |
| Can three uses improve the Bell score at the proposed noise? | No. The optimum is exactly $15127/20000$. Every optimal fixed encoder uses a single site up to a change of basis. At a nearby threshold, a common estimate of all one- and two-site observables exists through 136 sites and fails at 137. | [Three-use optimum](readout/README.md) · [PDF](readout/main.pdf) |
| How much must the receiver tell the sender to distill one ebit? | One reply suffices to approach the optimum, with unrestricted copies and free forward messages. At the proposed noise a strictly positive cost would prove zero solo capacity. The sign of the cost is open. | [Feedback cost](feedback/README.md) · [PDF](feedback/main.pdf) |
| Can two product words transmit when all product overlap tests pass? | Yes. Two words of length 3,000 give about $0.000543$ nats of coherent information on a different Pauli channel. A proof covers a whole family near dephasing. | [Product words](words/README.md) · [PDF](words/main.pdf) |
| Can a stabilizer code with many local checks work at the target? | Two classes of normalized code projectors are excluded at every length, including codes with arbitrary outer stabilizers on the specified inner blocks. | [Stabilizers](stabilizers/README.md) · [PDF](stabilizers/main.pdf) |
| How far does the spin-zero reduction go? | On the span of any selection of projected Bell products for a fixed pairing, the coherent information of the normalized projector grows at most as $\sqrt n$. | [Paired inputs](pairs/README.md) · [PDF](pairs/main.pdf) |
| Does placing one excitation in ever more positions prevent Bell fidelity from falling with the message dimension? | For isometric one-excitation codes on the target channel the optimal score has leading term $2.8061\ldots/d$, uniformly over the number of positions. The unrestricted exponent is still unknown. | [Bell transmission](marks/README.md) · [PDF](marks/main.pdf) |

## Status and credit

This is a research draft in [Open Physics](../../README.md). The [audit](PRIOR.md) separates prior results, parallel calculations and independent replays, including the [many-repetition numerical check](checks/osman/README.md). This draft has not undergone external peer review. The two Lean projects have distinct, documented scopes. They do not formalize the whole paper or settle the remaining all-length inequality.

[Open Quantum Problems C16](https://openquantumproblems.com/p/C16) · [C11](https://openquantumproblems.com/p/C11) · [Report an issue](https://github.com/nazeeh111/open-physics/issues)
