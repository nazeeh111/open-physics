# Can two zero-capacity qubit channels transmit together?

[Main paper](paper/capacity.pdf) · [Flagged channels](flags/README.md) · [LaTeX source](paper/capacity.tex) · [Download source archive](paper/capacity-source.tar.gz) · [Lean theorem](checks/goel/Threshold.lean) · [Exact checks](checks/README.md) · [Literature audit](PRIOR.md)

A sender has two noisy links. Each accepts one qubit and returns one qubit. Could using the links together transmit unknown quantum states at a positive rate when neither link can do so alone?

**The existence question remains open.** This project proves an exact threshold for a fixed pair and isolates the extra statement that would make it a superactivation example.

![At 24.365 percent total Pauli error the depolarizing channel paired with half damping has positive capacity. The solo sign remains open. At 25 percent both capacities vanish.](paper/threshold-map.png)

## The result in one equation

Let $D_q$ apply a uniformly chosen nonidentity Pauli with total probability $q$. Let $A$ lose an excitation with probability one half. For independent, memoryless uses without feedback, preshared entanglement or a classical side channel, and $0\le q\le 3/4$,

$$
Q(D_q\otimes A)>0 \quad\Longleftrightarrow\quad q<\tfrac14,
\qquad Q(A)=0.
$$

[Lean checks both directions](checks/goel/Threshold.lean) using the operational coding theorem in [Goel's pinned development](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion/tree/dabaf9e2cb3fa1b5e209040a2ade4c75758ed8b5). The proof transports the physical Kraus matrices through the two- and six-pair tests. The test length bounds the size of a witness. Reliable communication can require much longer codes.

The upper bar in the chart marks Goel's three-use certificate. [Osman's many-repetition construction](checks/osman/README.md) reports a slightly higher lower bound of $0.221448132226962043$, indistinguishable at this scale.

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

## Further tests of the solo channel

A useful test must say which inputs or measurements it covers. These companion papers separate the restrictions and link to their own proof checks.

| Question | Answer | Paper |
|---|---|---|
| Can three uses improve the Bell score at the proposed noise? | No. The optimum is exactly $15127/20000$. Every optimal fixed encoder uses a single site up to a change of basis. At a nearby threshold, a common estimate of all one- and two-site observables exists through 136 sites and fails at 137. | [Three-use optimum](readout/README.md) · [PDF](readout/main.pdf) |
| How much must the receiver tell the sender to distill one ebit? | One reply suffices to approach the optimum, with unrestricted copies and free forward messages. At the proposed noise a strictly positive cost would prove zero solo capacity. The sign of the cost is open. | [Feedback cost](feedback/README.md) · [PDF](feedback/main.pdf) |
| Can two product words transmit when all product overlap tests pass? | Yes. Two words of length 3,000 give about $0.000543$ nats of coherent information on a different Pauli channel. A proof covers a whole family near dephasing. | [Product words](words/README.md) · [PDF](words/main.pdf) |
| Can a stabilizer code with many local checks work at the target? | Two classes of normalized code projectors are excluded at every length, including codes with arbitrary outer stabilizers on the specified inner blocks. | [Stabilizers](stabilizers/README.md) · [PDF](stabilizers/main.pdf) |
| How far does the spin-zero reduction go? | On the span of any selection of projected Bell products for a fixed pairing, the coherent information of the normalized projector grows at most as $\sqrt n$. | [Paired inputs](pairs/README.md) · [PDF](pairs/main.pdf) |
| Does placing one excitation in ever more positions prevent Bell fidelity from falling with the message dimension? | For isometric one-excitation codes on the target channel the optimal score has leading term $2.8061\ldots/d$, uniformly over the number of positions. The unrestricted exponent is still unknown. | [Bell transmission](marks/README.md) · [PDF](marks/main.pdf) |

## Status and credit

This is a research draft in [Open Physics](../../README.md). The [audit](PRIOR.md) separates prior results, parallel calculations and independent replays, including the [many-repetition numerical check](checks/osman/README.md). This draft has not undergone external peer review. The two Lean projects have distinct, documented scopes. They do not formalize the whole paper or settle the remaining all-length inequality.

[Open Quantum Problems C16](https://openquantumproblems.com/p/C16) · [C11](https://openquantumproblems.com/p/C11) · [Report an issue](https://github.com/nazeeh111/open-physics/issues)
