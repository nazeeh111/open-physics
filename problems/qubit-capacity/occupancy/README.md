# Quantum capacity from the probability of reaching a protected subspace

[Read the 23-page paper](main.pdf) · [LaTeX source](main.tex) · [Rational checks](exact.py) · [Physical examples](numerical.py) · [Swap bound](swap.py) · [Rank and purity](spectral.py) · [25-qubit calculation](shor.py) · [Qubit problem](../README.md)

**Open Physics · Research draft · 1 January 2027**

A sender prepares one state of a noisy channel's inputs. The receiver checks whether the output lies in a chosen subspace. How can that experiment reveal whether the link can transmit an **unknown** state?

Choose a subspace with a hidden logical qubit. On this subspace, no measurement on any one output site can see the logical qubit, even with the other degrees of freedom left arbitrary. The larger the probability of reaching that subspace, the better the quantum code that can be built from it. This works for every finite-dimensional memoryless channel without assistance.

## A test using one input

Let $P$ be the projection onto a subspace of $n$ output sites. Compress each one-site observable $X$ to $PXP$ on the subspace. Generate the algebra of these compressed matrices. In a suitable basis its action splits into blocks, each repeated a certain number of times. Let $m_1(P)$ be the smallest repetition count. For qubits, it suffices to start with the identity and $3n$ one-site Paulis.

Write $p_N(P)$ for the largest probability of reaching $P$ through $n$ copies of the channel $N$. It is the largest eigenvalue of $(N^*)^{\otimes n}(P)$.

**Theorem 1** gives an exact characterization.

$$
Q(N)=0 \iff
p_N(P)\le 1-\frac1{8n}
\quad\text{for every length and every } P\text{ with }m_1(P)\ge2.
$$

One strict violation produces a transmitting code. A failed search at any finite collection of lengths cannot establish the universal bound.

**Theorem 2** turns a hit probability $p$ into a deterministic encoder and decoder with Bell fidelity at least $1-n(1-p)$. The projection is used to design the code. Communication never waits for a favorable outcome.

## The full rate

$$
Q(N)=\sup_{\{P_n\}}\limsup_{n\to\infty}\frac{\log_2 m_1(P_n)}{n},
\qquad n(1-p_N(P_n))\to0.
$$

There is also a version in which a small success probability is enough. Compute $m_k(P)$ by compressing all observables acting on at most $k$ sites, with $k$ a fixed positive fraction of $n$. **Corollary 13** shows that a subexponentially small hit probability, even with just one protected qubit, implies positive capacity. At zero capacity **Theorem 12** bounds it by an exponentially decreasing function, uniformly over those projections.

## What this gives for qubit channels

At total Pauli error $q=4873/20000$, half-amplitude damping as a partner gives positive joint capacity. Does the depolarizing channel transmit by itself?

| What a candidate subspace protects | What the proof says |
|---|---|
| Any one site may be lost | A hit above $1-1/(8n)$ would prove positive capacity. The [separate lower bound](../transition/README.md) improves the sufficient threshold to $1-0.2214489/n$. |
| Any $\lceil\sqrt n\rceil$ sites may be lost | A hit above $15/16$ suffices independently of length. |
| Any fixed fraction greater than $1.27\%$ of sites may be lost | The hit probability is exponentially small, even for one protected qubit. |

The last row follows by shifting the noise to the antidegradability boundary. The proof gives no lower bound on how large a fraction positive capacity would require. **Smaller positive fractions remain open, as does the capacity sign.**

Theorem 21 extends the single-input criterion to one-way distillation of a bipartite state. Alice tests a rank-one projection on her copies. Bob asks how often his conditional state lands in the protected space. The probability of Alice’s outcome may be arbitrarily small.

## Why the cloning point matters

At one quarter total error, the environment can supply a second receiver with the same marginal. Write $d=m_k(P)$ and $w=k^2/n$. **Theorem 20** proves that when $k=o(n)$ and $w\to\infty$,

$
 p_{D_{1/4}}(P)\le \frac1d+\exp[-(2/3-o(1))w].
$

The proof swaps the two receivers. Every term of a discrete polynomial becomes a pair of lower-degree expressions with a common decoder. Their swapped overlap is bounded by $1/d$. A sum of squares gives this coefficient even for a single qubit. The theorem also gives a finite bound for every antidegradable channel.

If $w=o(\ln d)$, a hit probability of at least $e^{-\beta w}$ for any fixed $\beta<2/3$ would have implied positive capacity for all cleaner depolarizing channels. The bound rules out that route.

**Proposition 26** gives a separate restriction on subspace size. The five-qubit perfect code saturates it. At the proposed noise a hit of subexponential probability with positive relative distance requires enhanced Pauli correlations at some weight between $0.02n$ and $0.488n$.

## Verification

The following commands start in this directory. Use Python 3.11 or later with assertions enabled. Only the last test needs NumPy.

~~~sh
python3 -I -B exact.py
python3 -I -B shor.py
python3 -I -B swap.py
python3 -I -B spectral.py
python3.13 -B numerical.py
~~~

- The exact checker solves 66 finite moment problems, constructs matching laws attaining the constants and verifies 820 discrete polynomial identities.
- The Shor check accounts for all $4^{25}$ Pauli errors by grouping them according to syndromes. It distinguishes a code input from a maximizer and checks how far a change of shell can go.
- The swap and spectral checks verify 191 discrete grids, the two clone marginals, a five-qubit common decoder, the shorter-grid approximation and the rank bound at equality.
- The matrix tests exercise the polar encoder, two sectors of different multiplicities, an entangled auxiliary register, a complex Alice filter and inner decoders with irregular receiver dimensions.

The proofs of the limiting statements are mathematical. These computations test the finite constructions. This draft has not been externally peer reviewed.

## Background

The finite extraction uses the range test on a Stinespring dilation studied by [Yan and Gan, Section 5](https://hexagonmath.org/pdf/2612.06437#page=10). The projection in our criterion acts on the receiver alone. The amplification argument uses polynomial approximation of the joint physical range as in [Beigi and Tomamichel, Lemma 3](https://arxiv.org/pdf/2609.11771#page=10). The [approximate inclusion–exclusion problem](https://research.ibm.com/publications/approximate-inclusion-exclusion--1) governs the sharp comparison of the count laws. The auxiliary sign equivalence used for one-way distillation is [Goel's Choi-channel reduction, Section 4.2](https://hexagonmath.org/pdf/2612.01781v1#page=12).

## Rebuild the paper

Use pdfLaTeX with AMS-LaTeX, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark. The figures and references are embedded.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
~~~

The output is `build/main.pdf`. The reference build used TeX Live 2026.
