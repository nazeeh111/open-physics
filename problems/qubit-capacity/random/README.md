# Stabilizer coding for depolarizing noise and its complement

[Read the 13-page paper](main.pdf) · [LaTeX source](main.tex) · [Exact checks](exact.py) · [Physical and numerical tests](numerical.py)

**Open Physics · Research draft · 1 January 2027**

A sender puts a quantum message into a stabilizer code. Noise sends one output to the receiver and another to the environment. How often could a decoder with access only to the environment return the message **exactly** and announce success?

At total Pauli error probability $q=4873/20000$, a uniformly random code of rate below **0.1872337089 qubits per use** typically allows that recovery with exponentially small failure probability. The receiver channel on the entire code then admits exponentially many identical marginals. This rules out reliable transmission to the receiver even if one chooses a smaller subspace inside that code.

**The unrestricted capacity sign at this noise remains open.** The result leaves room for exceptional codes and for encoders outside these subspaces.

## A finite example

Take 60,000 physical qubits. Choose the commuting Pauli check space uniformly among those encoding the indicated number of logical qubits. Each row gives a rigorous guarantee for the resulting receiver channel.

| Logical qubits | Equal receiver marginals | Upper bound on exception probability |
| ---: | ---: | ---: |
| 9,000 | 8,192 | $2^{-10}$ |
| 9,600 | 128 | $2^{-6}$ |
| 9,900 | 16 | $2^{-4}$ |
| 10,000 | 8 | $2^{-4}$ |

Equal marginals mean that one quantum channel can supply that many outputs, each with the same reduced state as the usual receiver. The outputs can be correlated. The proof uses integer comparisons on two adjacent error weights per row, followed by a bound on the binomial tail. The table uses no sampling.

## The transition and the optimal message size

Use bits and let $H$ and $V$ be the mean and variance of the information $-\log_2 p_j$ of one Pauli error letter. Its distribution is $p=(1-q,q/3,q/3,q/3)$. Write $\Phi$ for the standard normal distribution function.

**Theorem 1** covers $0<q<3/4$ with $H>1$. If a random stabilizer code carries $n(H-1)+z\sqrt{nV}+o(\sqrt n)$ qubits, the probability of exact recovery from the environment tends to $1-\Phi(z)$. The result uses the least likely logical error at each syndrome. A syndrome is the collection of outcomes of the commuting checks. An average over the logical errors could miss a single zero in every syndrome, which would make exact recovery impossible.

**Theorem 2** optimizes over all stabilizer encoders onto their full code spaces, with arbitrary decoders. At fixed error tolerance $0<\epsilon<1$ put $g=\sqrt{nV}\,\Phi^{-1}(\epsilon)$. The largest transmissible number of qubits has the following expansion.

| Decoder receives | Error criterion | Noise interval | Logical qubits |
| --- | --- | --- | --- |
| Environment | Entanglement infidelity | $0.2175<q<3/4$ | $n(H-1)+g+O(1)$ |
| Environment | Exact on success, failures flagged | $0.2175<q<3/4$ | $n(H-1)+g+O(\log n)$ |
| Receiver | Entanglement infidelity | $0<q<q_{\mathrm L}$ | $n(1-H)+g+\tfrac12\log_2 n+O(1)$ |

The root $q_{\mathrm L}$ lies strictly between 0.146394 and 0.146395. The logarithmic coefficient for exact recovery with a flag remains undetermined.

**Lemma 7** compares likelihood moments of two nested Pauli partitions as the noise changes. The proof differentiates a classical expression at strictly positive Rényi orders. **Lemma 9** preserves the probability scale of one error weight under a change of measure. **Lemma 10** bounds the fraction of a fixed weight that a receiver can correct, allowing different physical errors to act identically on the code.

## Prior results and dependencies

- The optimized converse for the environment uses [Yan and Gan, Theorem 1](https://hexagonmath.org/pdf/2612.10259v1) at Bloch multiplier 0.71. Their statement optimizes coherent information at every length. Theorem 1 of the present paper and the finite table are independent of this preprint.
- The optimized receiver converse uses [Lyu and He, Theorems III.2 and VI.1](https://arxiv.org/pdf/2612.20408), which establish the first-order stabilizer capacity at low noise. [Tomamichel, Theorem 6.5](https://arxiv.org/pdf/2607.23450) gives exponential decay above the coherent information of a stabilizer input by a linear amount.
- [Ostrev, Theorem 9](https://arxiv.org/pdf/2408.15202) gives the logarithmic term for identifying the physical error. [Mao and Fang, Theorem 1.2](https://arxiv.org/pdf/2612.20522v2) obtain the receiver expansion for unrestricted codes over a smaller qubit interval. Here the low-noise expansion allows degenerate stabilizer codes throughout the open Lyu–He interval.

## Reproduce the checks

From this directory use Python 3.11 or later. The first program requires only the standard library. The second also needs NumPy. The commands use the interpreters checked in this workspace.

~~~sh
python3 -I -B exact.py
python3.13 -B numerical.py
~~~

The exact program verifies the 60,000-site bounds, the 25 plotted normal probabilities, the numerical constants and the 60 rational curvature coefficients in Yan and Gan's comparison. It checks both quotient collision calculations on all 549 isotropic spaces through three sites, 5,733 commuting extension steps and both changes of measure on all two-site codes. Expect `All exact checks passed.`

The numerical program constructs 92 physical Pauli dilations with complex logical bases and tests 590 logical matrix units for exact recovery on success. It tests 3,294 heat-flow comparisons in both directions, including derivatives by centered differences, and 113 error-shell examples. It also checks that reversing the sign of the moment or extracting too much fixed output fails. Expect `Wrong-sign moment and excessive fixed-output controls rejected.`

The proofs for all lengths are analytical. The programs verify finite instances and constants. They do not independently establish the two cited entropy theorems.

## Rebuild the paper

Use a recent TeX Live with pdfLaTeX, AMS-LaTeX, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -halt-on-error -no-shell-escape -file-line-error -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
cmp main.pdf build/main.pdf
~~~

Two builds with pdfTeX 1.40.29 from TeX Live 2026 produced identical bytes. Other font or TeX versions can change the result.
