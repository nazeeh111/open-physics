# From entropy loss to two matrix estimates

[All-rank paper](../paper/cover.pdf) · [Fair and supporting-plane regions](Sector.md) · [Acceptance checks](TestingAcceptance.lean) · [Axiom report](testing-axioms.txt)

For the physical deficit $D$ in bits, write $G=(\log 2)D$. Two Lean theorems supply the estimates of the information-loss lemma in Section 2 of the paper. They hold for arbitrary positive definite qubit–qutrit states and complementary qubit frames. The two qutrit readouts can be arbitrary orthonormal frames. The theorems keep the measured signs of the biases.

* [information_estimate](CQC/TestSharp.lean) bounds $2G$ below by the label loss, $79/100$ times the phase remainder and the corrected planar Jensen difference. [TestInformation](CQC/TestInformation.lean) defines these terms. The logarithmic-mean quadratic form on the off-diagonal block is evaluated in a spectral frame. The coefficient follows from the [closed-ball estimate](CQC/HiddenComplete.lean), including the case of a negative signed correction.
* [cheap](CQC/MatrixCenter.lean) gives $2G\ge (2/3)\mathcal I(B)-(107/500)a^2$. Here $B$ is the centered qutrit readout for the second setting, $\mathcal I$ is its Wigner–Yanase skew information and $a^2$ is the measured score variance for the first. [MatrixRoot](CQC/MatrixRoot.lean) identifies the skew information and the quadratic price with the Hilbert–Schmidt expressions in [CentralMatrix](CQC/CentralMatrix.lean).

These are intermediate estimates. Neither assertion by itself establishes the sign of the full deficit. Positivity is strict where the proof uses inverse logarithmic means. The separate [boundary argument](CQC/CoverBoundary.lean) and [application](CQC/ThreeEstimates.lean) explain how uniform regional estimates pass to all ranks.

## The binary test

Let $C$ and $L$ be finite Hermitian matrices with $C>0$ and $C\pm L>0$. In an eigenbasis of $C$ with eigenvalues $d_i$, write

$$
\mathcal Q_C(L)=\sum_{i,j}\frac{|L_{ij}|^2}{\operatorname{LM}(d_i,d_j)}.
$$

The logarithmic mean on the diagonal is $d_i$. The [remainder](CQC/TestCompensation.lean) is

$$
\log 2\left[S(C)-\frac{S(C+L)+S(C-L)}{2}\right]-\frac12\mathcal Q_C(L).
$$

Here $S$ uses the spectral sum in bits, also for unnormalized positive matrices. [TestFrenkel](CQC/TestFrenkel.lean) proves that this remainder is a limit of nonnegative weighted binary tests. The proof uses the following steps.

1. [Inertia](CQC/TestInertia.lean) and [integration of the eigenvalue count](CQC/TestSlice.lean) convert a test at a fixed positive threshold into a trace of the positive part. A threshold tie contributes zero.
2. [Determinants](CQC/TestDeterminant.lean) and [the second moment](CQC/TestQuadratic.lean) identify an integrable [compensated density](CQC/TestDensity.lean). At each shift $s>0$ it is the sum of $(-\log(1-r^2)-r^2)/2$ over eigenvalues $r$ of $(C+sI)^{-1/2}L(C+sI)^{-1/2}$.
3. [Positive finite sums](CQC/TestWeights.lean) approximate this scalar function from below. The [profiles](CQC/TestProfile.lean) are integrable before taking the limit. Dominated convergence therefore needs no measurable choice of a diagonalizing basis.
4. [Block and classical measurements](CQC/TestLoss.lean) decrease the tests. [TestReadout](CQC/TestReadout.lean) and [TestRetained](CQC/TestRetained.lean) apply the result to the two measurements in the actual six-dimensional system. [TestDecomposition](CQC/TestDecomposition.lean) combines the losses.

The second estimate uses [the inverse-metric variational bound](CQC/MatrixSimpson.lean) and [an independent scalar supporting plane](CQC/FixedTangent.lean). Its [rational polynomial check](CQC/FixedPolynomial.lean) is proved in Lean.

## Reproduction

Use Lean 4.19.0 and the checked-in Lake manifest. Run the following commands from the directory containing this file.

~~~sh
lake build CQC.TestSharp CQC.MatrixCenter
lake env lean -DwarningAsError=true TestingAcceptance.lean > testing-check.txt
cmp testing-check.txt testing-axioms.txt
~~~

The examples test a threshold tie, a zero mode, a repeated positive eigenvalue and the exact types of the measurement and entropy estimates. The report checks transitive axiom dependencies. Its only axioms are Lean's standard `propext`, `Classical.choice` and `Quot.sound`.

## Sources and contributions

The mathematical argument and notation follow Section 2 of the [manuscript](../paper/cover.tex) and its cited predecessors. For the integral method see P. E. Frenkel, [Integral formula for quantum relative entropy implies data processing inequality](https://arxiv.org/abs/2208.12194), and C. Hirche and M. Tomamichel, [Quantum Rényi and f-divergences from integral representations](https://arxiv.org/abs/2306.12343v3).

Nazeeh Abdul-Hadi directed the investigation. Codex developed and tested the Lean proofs, including the finite-threshold approximation and the reduction to the actual readouts. The proof reuses the earlier project modules on recovery, geometry, curvature, the hidden coordinate, and matrix inequalities, with the shared contributions recorded in [Sector.md](Sector.md).
