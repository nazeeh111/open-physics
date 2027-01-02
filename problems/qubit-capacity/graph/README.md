# The capacity of codeword-stabilized codes on Pauli channels

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Bell and entropy checks](numerical.py) · [Graph checks](vectors.py) · [Qubit problem](../README.md)

**Open Physics · Research draft · 1 January 2027**

A stabilizer basis consists of the simultaneous eigenvectors of a maximal family of commuting Pauli checks. A codeword-stabilized (CWS) code can use **any subset** of one such basis. The set of labels need not be linear, and its size need not be a power of two. At a fixed length this freedom can matter. A [five-qubit nonadditive code](https://arxiv.org/abs/quant-ph/9703002) can protect six states against loss of any one qubit.

**Theorem 1** proves that CWS codes and stabilizer codes have the same capacity on every memoryless qubit Pauli channel. Above this rate, Bell fidelity decays exponentially with block length for any decoder. This leaves open whether unrestricted codes can do better.

## The converse works inside an arbitrary encoder

The sender transmits half of a maximally entangled state of dimension $M$. Bell fidelity is the overlap with the original state after decoding. Let $C_n$ be the largest coherent information of a normalized stabilizer code projector on the given $n$ uses.

**Theorem 2** projects the encoder output onto any subset $A$ of one stabilizer basis before the noise. The Bell overlap $F_A$ includes the probability of passing that projection. For every rate gap $r>0$, there is $c>0$ such that at all sufficiently large lengths

$$
\log_2 M\ge C_n+rn,\quad |A|\le M2^{cn}
\quad\Longrightarrow\quad F_A\le2^{-cn}.
$$

The result permits different Pauli laws on different sites, provided the errors are independent. A reliable code above the stabilizer rate must put vanishing average input mass on every such set, in every stabilizer basis.

The proof separates a Pauli error into a shift of the basis label and a change of phase. A non-negligible Bell overlap forces a bias in the binary pairing between two independent differences. Approximate duality supplies one linear space where both the shift and phase can be recovered with short lists. Additional commuting checks reduce the lists to a reliable stabilizer code on the same sites at a loss of $o(n)$ logical qubits. The two initial guesses may succeed on disjoint sets of errors.

## One test at the receiver

**Theorems 7 and 8** instead place the projection at the receiver. Write $p_N(P)$ for the maximum probability of reaching $P$ on any one input. On the range of $P$, compress every one-site Pauli, then generate the algebra of those compressed matrices. Let $m_1(P)$ be the smallest multiplicity of its irreducible actions.

For a memoryless Pauli channel $N$, positive stabilizer capacity is equivalent to finding some length and a nonzero projection diagonal in a stabilizer basis with

$$
m_1(P)\ge2,\qquad p_N(P)\ge1-\frac{3}{20\sqrt n}.
$$

The graph theorem calculates the multiplicities exactly. A graph on physical errors and its projection onto basis labels record which copies can be related by translations and which internal paths anticommute. In Figure 2 three equivalent components and one anticommuting pair give $3\cdot2=6$ copies on a twelve-dimensional receiver space. The same construction gives a finite list of logical errors for an ordinary stabilizer code.

At zero stabilizer capacity, protecting against loss of a fixed positive fraction $\delta$ of sites forces the hit probability to decay at least as $\exp[-(\delta^2/2-o(1))n]$, even for one protected qubit. The [general receiver criterion](../occupancy/README.md) treats unrestricted projections and the unrestricted quantum capacity.

## What the results cover

| Coding promise | Conclusion |
|---|---|
| CWS code and any decoder | Exponential strong converse above the stabilizer rate |
| Arbitrary isometry with one pure stabilizer codeword | Stabilizer rate bound for vanishing error uniformly on all inputs with a reference |
| Arbitrary isometry whose normalized code state has an ensemble with constant positive weight on pure stabilizer states | Stabilizer rate bound for vanishing Bell error |
| Arbitrary quantum code with no promise | Necessary spread in every stabilizer basis if its reliable rate exceeds the stabilizer rate |

The [asymmetric Pauli analysis](../biased/main.tex) supplies two explicit laws with zero stabilizer capacity, so all positive-rate CWS codes have exponentially small Bell fidelity there. The unrestricted capacity signs are separate questions. At total depolarizing error $4873/20000$, this paper determines neither the stabilizer nor the unrestricted capacity sign.

## Reproduce the checks

Run these commands from this directory with Python 3.11 or later, NumPy, and assertions enabled. The reference run used Python 3.13 and NumPy 2.5.2.

~~~sh
python3.13 -B numerical.py
python3.13 -B vectors.py
~~~

- The numerical checker compares the Bell expression with Kraus traces on 90 seeded complex encoder and decoder examples. It checks the conditional phase sampling and list counts, exercises 72 environment comparisons, and includes a negative control for independently resampling the shift.
- The graph checker enumerates components and logical error classes, compares multiplicities with spectra of compressed matrices, and tests Knill–Laflamme equations for all error differences in the selected examples. The examples include a nontrivial radical, a radius-one neighborhood and a case where loops eliminate candidate copies.

The integer graph operations are exact. Matrix and entropy comparisons use floating point. The asymptotic statements follow from the proof. This draft has not undergone external peer review.

## Background and build

The threshold comes from [Hamada's stabilizer coding theorem](https://arxiv.org/pdf/quant-ph/0207113). [Tomamichel's converse](https://arxiv.org/abs/2607.23450) treats full stabilizer eigenspaces at their own coherent information. The paper proves the needed form of approximate duality directly. It uses the iteration and Balog–Szemerédi–Gowers estimate in [Section 2 and Theorem 2.2 of Ben-Sasson, Lovett and Zewi](https://arxiv.org/pdf/1111.5884#page=7) and the coset covering bound in [Theorem 1.2 of Gowers, Green, Manners and Tao](https://arxiv.org/pdf/2311.05762#page=2).

Use pdfLaTeX with AMS-LaTeX, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark. Both figures and the bibliography are embedded.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -file-line-error \
    -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
~~~

The output is in the build directory. The reference build used TeX Live 2026.
