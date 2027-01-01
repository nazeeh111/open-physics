# One diamond, three different questions

A controlled nitrogen-vacancy register is a useful test of spatial claims. It permits operations that are difficult in bulk magnets. We can compare a quantum state on identified sites with the result of sacrificing some sites to distribute entanglement among the others. This is an externally prepared state in a solid. It is not an equilibrium phase of diamond.

[Bradley and collaborators](https://arxiv.org/pdf/1905.02094) already demonstrated pair preparation throughout a ten-qubit register and genuine entanglement of up to seven qubits. We use the same measurements to ask three further questions.

1. How far apart and how far from any common plane must the carbon sites of **one** genuinely entangled preparation be?
2. How much can one helper change the usable entanglement of two endpoints, even allowing an adversary to optimize all operations after a loss?
3. How many different output states are required to account for the 45 pair **preparations**?

[Source records](../quantum_ruler/data/diamond.json) · [Independent coupling reconstruction](lattice.md) · [Executable calculation](../quantum_ruler/diamond.py)

## Two archives with different site names

The register contained an electron qubit, a nitrogen qubit and eight carbon-13 spins in a diamond held at 3.7 K. The electron and nitrogen use two-level encodings. The reported observables must refer to actual qubits, with any leakage or conditioning effects covered by the stated uncertainty. We assume all readouts grouped into one preparation refer, within the stated budgets, to one common reduced spin state at the end of the preparation. The supplementary protocol uses basis-dependent refocusing and conditioning after entangling. If echoes recover coherence from environmental memory, an overlap inferred from that readout need not be an overlap of the earlier spin state. Any such difference must be covered in the budget. The erasure benchmark grants access only to the surviving spins, with no access to an environment correlated with them.

We matched both carbon precession frequencies in [register Table S1](https://arxiv.org/pdf/1905.02094#page=13) to [imaging Table 1](https://arxiv.org/pdf/1905.02095#page=10), converting kHz to Hz. Every pair of printed centers matches exactly and uniquely. The closest alternative for any label differs by at least 1,028 Hz in at least one frequency. This is a consistency check on identity. It is not a statistical independence claim. The register paper uses the same surrounding 27 spins for simulations and cites the imaging experiment for distances. The two papers share experimental information.

| Register | C1 | C2 | C3 | C4 | C5 | C6 | C7 | C8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Imaging study, carbon number | 9 | 18 | 12 | 5 | 19 | 6 | 14 | 10 |

A [later study](https://arxiv.org/pdf/2307.06939#page=12) retains the imaging labels and the nominal locations of these eight sites in its Table I. It reports a discrepancy concerning the frequency shift of site 19 on p. 27. Our matching uses the two originally tabulated frequencies. The independent lattice test uses carbon-carbon couplings, with no fitted hyperfine shift entering the position calculation. The later discrepancy motivates two omission checks. Dropping that site's coordinate leaves a thickness constraint from the other four boxes. Deleting site 19 and its eight incident couplings from the first 72 admits a plane for the other four carbons. The [full network calculation](network.md) omits all nine incident readings from 108. Those 99 remaining readings exclude a plane even under the wider rounding budget.

Two distance estimates are given directly in the register paper, p. 8. They are 0.96(3) nm for C1–C6 and 1.38(7) nm for C2–C5. They motivate an additional check of the coordinate identification. These are estimates derived from spin imaging.

## Readout and uncertainty choices

The measurement source is [the combined preprint, version 2](https://arxiv.org/pdf/1905.02094v2), including Supplement V B–C, S6 and S8, and the [published article](https://doi.org/10.1103/PhysRevX.9.031045). We use the **measured fidelity** columns. Predictions from a noise model do not enter the analysis. Fidelity to a pure target means its projector expectation.

The supplied input preserves disagreements between printed values. For five and seven spins the Fig. 7 caption gives 0.804(6) and 0.589(5). Table S8 gives 0.813(6) and 0.615(5). The electron–C7 error differs in the two triangles of Table S6. For each number $v(e)$ form the interval $v\pm(me+b)$, with $e$ read in units of the last digit. Take the **outer hull** over all available versions in this record, then intersect with the physical interval. We assign no cause to the differences.

The worked scenario uses $m=2$ and $b=0.01$. It asks what follows **if** all the indicated bounds hold, including residual readout errors, rounding, selective photon detection, leakage, drifts, statistical error and measurement crosstalk. The experiment includes readout correction based on initialization and parity measurements. It also uses conditioning and separate sequences to reconstruct different outcomes. The experiment does not supply a joint 1% calibration guarantee. The number 0.01 is an absolute sensitivity debit. A fitted error times two is not a confidence region for the full table. The two- and three-error cases in the atlas must not be interpreted as probabilities.

### One prepared state in three dimensions

Use local basis labels to write the intended Greenberger–Horne–Zeilinger state as
$$ |G_n\rangle=(|0^n\rangle+|1^n\rangle)/\sqrt2. $$
On the nuclear qubits the two labels stand for the $+$ and $-$ states of Eq. 5 in the experiment. The qubits were added in the order electron, C5, C2, C6, nitrogen, C1, C3, C4. Different register sizes are separate preparations.

Every product across any nontrivial cut has squared overlap at most $1/2$ by the two equal Schmidt coefficients. If the measured overlap is at least $g$, the weight of genuinely entangled vectors is at least $\max(0,2g-1)$ in **every** pure-state ensemble, including mixtures of different partitions. A positive bound implies that the specified reduced register is genuinely entangled even if there are other spins in the crystal.

| Qubits | Overlap floor | Minimum genuine weight |
|---:|---:|---:|
| 3 | 0.921 | 84.2% |
| 4 | 0.803 | 60.6% |
| 5 | 0.782 | 56.4% |
| 6 | 0.671 | 34.2% |
| 7 | 0.569 | 13.8% |
| 8 | 0.345 | 0% |

A false certification flag is unresolved. Even a maximally entangled GHZ state with a different relative phase could have overlap 0.365. A fully separable mixture can also match that value.

The seven-spin experiment includes **five carbon sites**. There are two distinct geometric tests. One covers coordinate intervals around the published reconstructions. The other enumerates arrangements directly from measured dipolar frequencies without inputting a coordinate fit. Both require a nonzero thickness for these five sites at their stated budgets. See [the spatial proof](lattice.md). This does not establish that the five-carbon state obtained by discarding the electron and nitrogen is entangled. The next calculation describes what can be achieved by using those two spins before they are discarded.

## What a helper's measurement can change

Take any desired subset $S$ of at least two sites and let $R$ contain every remaining site in the preparation, with $|R|\ge1$. Measure each helper in the $X$ basis of the chosen labels. If the outcome parity is odd apply $Z$ to one output spin. Forget the outcomes. For the ideal input this deterministic channel produces $G_S$. Therefore it produces a state of overlap at least $g$ for every allowed input. Indeed its pulled-back target projector $P$ lies between zero and the identity and satisfies $P|G_n\rangle=|G_n\rangle$, so $P\succeq |G_n\rangle\langle G_n|$.

This holds for **every choice** of output subset. It applies one choice per copy. There is no simultaneous multiplication of Bell pairs. In the seven-spin example the ideal operation can leave genuine entanglement on the five specified carbon spins. The conclusion uses the measured initial-state constraint and ideal local controls. It does not report a measurement of that final state.

### Lose even one helper before processing

Suppose one helper is first traced out. Allow any deterministic operation on the survivors that sends fully separable states to fully separable states. This includes local quantum operations and classical communication, without added entanglement. No outcome can be discarded to improve the reported overlap. The ideal GHZ input now gives a fully separable mixture and so has output overlap at most $1/2$.

For $g\ge1/2$ the actual output overlap is at most
$$ \frac12+\sqrt{g(1-g)}. $$
For $g<1/2$ use one. To see the nontrivial bound, purify the actual state and choose a purification of the ideal state with overlap at least $\sqrt g$. This is possible by projecting onto the ideal vector and normalizing the environmental vector. Propagate through an isometry of the loss and channel, then project onto the target or its orthogonal complement. Cauchy–Schwarz gives $\sqrt g\le \sqrt{pf}+\sqrt{(1-p)(1-f)}$, where $p\le1/2$ and $f$ are the ideal and actual output target probabilities. For $f\ge1/2$ the right side is maximized at $p=1/2$. Squaring and solving the resulting quadratic gives the bound.

For a two-qubit output its **concurrence** is at most $2\sqrt{g(1-g)}$ in this same regime. A pure two-qubit state with squared overlap $x$ to a product vector has largest Schmidt probability at least $x$. Its concurrence is at most $h(x)=2\sqrt{x(1-x)}$ when $x\ge1/2$, and at most one otherwise. This piecewise $h$ is concave and nonincreasing. To apply it to the mixed output, express the ideal separable output by a purification with orthogonal flags for product vectors. An isometry on the environment, enlarged if needed, puts its propagated purification in this form. Apply the same isometry to the actual purification. Let the actual flag probabilities be $q_i$, the ideal ones $p_i$ and the squared conditional overlaps $x_i$. The preserved overlap is bounded by $\sum_i\sqrt{p_iq_ix_i}\le\sqrt{\sum_i q_i x_i}$. The concurrence of the actual mixture is bounded by $\sum_i q_i h(x_i)\le h(g)$ by convexity and Jensen's inequality. Zero-probability flags can be completed arbitrarily.

With the helpers intact, the output concurrence is at least $\max(0,2g-1)$ by Bell overlap. Thus a strict gain over **any** deterministic loss strategy follows for $g>(1+1/\sqrt2)/2$. The guarantee can tolerate a reduction $d$ of the corrected target overlap by replacing its lower bound by $\max(0,g-d)$. For every reported guarantee using $d$, require that the implemented corrected overlap drops by at most $d$ relative to **ideal parity correction on the same input**. A floor on the final overlap alone is insufficient for the fixed-target comparison below. One cannot infer such a loss budget from a single-qubit gate fidelity.

**Sharpness for the prescribed correction.** Write $G$ in $S,R$ order and take
$$ |\psi\rangle=\sqrt g\,|G\rangle
  + i\sqrt{(1-g)/2}\,(|0_S1_R\rangle-|1_S0_R\rangle). $$
Here $0_S$ denotes all zeros and likewise for the other strings. The unassisted pair has off-diagonal magnitude $\sqrt{g(1-g)}$ in the span of its two equal strings, with diagonal entries $1/2$. A phase rotation achieves the erasure overlap bound. The parity correction with outcomes forgotten leaves equal diagonals and off-diagonal entry $(2g-1)/2$. Concurrence for either matrix is twice the off-diagonal magnitude, as follows directly from the [two-qubit formula](https://doi.org/10.1103/PhysRevLett.80.2245). These states attain the stated ideal-control difference for $g\ge1/2$. Keeping the full outcome record or optimizing the correction can improve a particular input.

For the three-spin case, letting the electron assist the C2–C5 pair gives concurrence at least 0.842. Losing the electron first gives at most 0.53948. The guaranteed difference exceeds **0.30252**. The overlap advantage exceeds 0.15126. The reported 1.38 nm is a nominal separation. The separate heralded pair experiment cannot be used as a measurement of this deterministic contrast.

### Keeping the same output target

For a fixed output basis one can also ask for the gain in target probability relative to simply tracing out $R$, with no reoptimization. The exact worst-case difference for the ideal protocol is
$$
 D_{\min}(g)=
 \begin{cases}
 4g/3-1 & 0\le g\le 9/10,\\
 1/2-\sqrt{g(1-g)} & 9/10\le g\le1 .
 \end{cases}
$$
This is a statement about fidelity with a specified state. A better overlap with one target need not imply higher concurrence.

Let $G_S^\pm$ be the two equal-string cats with relative signs $\pm$, and let $\Pi_R^-$ select odd $X$ parity. The difference observable is
$$D=(P_{G_S^-}-P_{G_S^+})\otimes\Pi_R^-.$$
On $A=G_S^+G_R^+$ and $B=G_S^-G_R^-$ it has eigenvalues zero and one, with $G_n=(A+B)/\sqrt2$. For $t\ge0$ the bottom of $D-tP_{G_n}$ is $\min(-1,(1-t-\sqrt{1+t^2})/2)$. At $t=4/3$ the two branches meet. Adding $tg$ proves the first line. For larger $g$ choose $t=(2g-1)/(2\sqrt{g(1-g)})$, taking a limit for $g=1$. This gives the second line. The vector $\sqrt g\,G_n+\sqrt{1-g}(A-B)/\sqrt2$ attains that line. For smaller $g$ mix the vector at $9/10$ with $G_S^+G_R^-$ in proportions $10g/9$ and $1-10g/9$. This proves sharpness. In the five-spin experiment the fixed-target gain exceeds 0.04266.

Related work studies [localizable entanglement from witnesses](https://doi.org/10.1088/1367-2630/aac485), [controlled teleportation](https://www.nature.com/articles/s41598-018-33185-5) and [gain versus measurement loss](https://arxiv.org/abs/2206.07731). The comparisons here explicitly fix the parity correction, include mixed inputs and specify whether the benchmark can reoptimize. No priority claim is made.

## How many preparations could explain the pair table?

Count the minimum size of a bank of fixed ten-qubit density matrices whose setting-dependent **classical mixtures** reproduce the 45 reported Bell projector intervals. The model allows arbitrary internal entanglement and arbitrary probabilities for choosing a bank entry. It does not allow setting-dependent gates or further conditioning after the mixture is chosen. The bank describes the effective outputs, including any earlier heralding. It is not a lower bound on memory or circuit complexity.

A mixture reaching a floor must have a member reaching it. For two different partners of the electron let $P,Q$ be the two Bell projectors extended by identity. A common rotation puts both targets into singlets by using independent bases on their two other sites. Direct contraction gives $PQP=P/4$ and $QPQ=Q/4$. The two ranges have overlap norm $1/2$, so $\|P+Q\|=3/2$. No state can meet two floors whose sum exceeds this. In the worked scenario the smallest two electron floors are 0.76 and 0.80. **At least nine outputs** are needed. The argument is related to [singlet monogamy](https://arxiv.org/abs/0901.3626).

Nine also suffice for the scalar constraints. Partition the complete graph on ten labels into nine disjoint-edge rounds. Fix the electron and use the other labels modulo nine. At round $r$ pair the electron to $r$ and pair $r+k$ to $r-k$ for $1\le k\le4$. Every edge occurs once. For each round take a tensor product of five two-qubit density matrices independently matching their respective fidelities. These are mathematical alternatives, not the actual sequence reported by the experiment.

A stronger check bounds the trace distance between members that meet different electron floors. The observable $H=(P-Q)/(\sqrt3/2)$ has norm one. In the joint support of the projectors it is a direct sum of two-dimensional blocks with diagonal entries $\pm\sqrt3/2$ in the $P$ basis and off-diagonal magnitude $1/2$. Outside that support it is zero. For $p=\operatorname{Tr}P\rho\ge1/2$, positivity gives
$$\langle H\rangle_\rho\ge (\sqrt3/2)(2p-1)-\sqrt{p(1-p)}.$$
The right side is increasing there. Interchanging the partners reverses $H$. Summing the two bounds and dividing by two gives a lower bound on $\frac12\|\rho-\sigma\|_1$. The two weakest floors guarantee more than 0.07143. This concerns comparisons of separately prepared outputs. Reading the 45 fidelities as simultaneous marginals would contradict the same inequality.

## Reproduce

```sh
python3 -S -m quantum_ruler register --errors 2 --bias 0.01
python3 -S -m quantum_ruler assist --lower .921 --loss 0.02
python3 -S -m quantum_ruler register --errors 3 --bias 0.03 --coordinate-errors 3
python -m unittest tests.test_diamond -v
```

The next decisive run would interleave a common preparation followed randomly by loss of the electron, full parity correction with all outcomes kept, or a readout of the initial overlap. Record both photon outcomes and the selection probabilities in each basis. For nuclear concurrence, recover the full two-qubit density matrices or directly bound the witnesses with simultaneous uncertainty. Publish the coordinate lookup and a budget for basis-dependent readout errors. A one-sided gain test can be set before collecting the new data.
