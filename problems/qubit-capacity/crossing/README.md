# Crossing zero in quantum reverse hypercontractivity

[Paper](main.pdf) · [LaTeX source](main.tex) · [Rational certificate](exact.py) · [Matrix tests](numerical.py) · [Main qubit study](../README.md)

**Open Physics · Research draft · 1 January 2027**

A noise estimate can fail on one qubit if the power used to measure its output crosses zero. The paper locates the discontinuity, gives a two-by-two counterexample and proves a replacement for arbitrary tensor powers.

The statement examined is [Beigi, Datta and Rouzé, arXiv:1804.10100v2, Corollary 20](https://arxiv.org/pdf/1804.10100v2#page=19), with the weighted functional in [equation (12)](https://arxiv.org/pdf/1804.10100v2#page=5). The counterexample concerns a strictly negative output order and a strictly positive input order. Section 6 proves the two same-sign ranges separately.

## One effect on the target channel

Send the unit vector $\psi=(3|0\rangle-|1\rangle)/\sqrt{10}$ through the depolarizing channel at total Pauli error $4873/20000$. Measure the effect

$$
M=\frac14\begin{pmatrix}3&1\\1&3\end{pmatrix}.
$$

Its probability is **exactly 0.64873**. The uncorrected estimate would make it larger than 0.66. The paper checks both the factorization of the channel and the two eigenvalue estimates. This eliminates a possible proof of a bound at the proposed noise. The [random-cut proof](../entanglement/README.md) is independent of that estimate. **The solo-capacity sign remains open.**

## What replaces the estimate

For a state $\rho$ of full rank and a strictly positive matrix $X$, the two one-sided limits of

$$
N_{p,\rho}(X) = \left(\operatorname{Tr}[(\rho^{1/(2p)}X\rho^{1/(2p)})^p]\right)^{1/p}
$$

are unequal exactly when $X$ and $\rho$ fail to commute. The limits are products of principal determinants taken in opposite orders.

For a two-level state with probabilities $a>b>0$, a channel that retains $X$ with probability $r$ and otherwise replaces it by its mean needs $r^2\le b/a$ to compare the two zero-order limits. This condition is **exact for one copy**. For $n$ copies, Theorem 10 proves the sufficient bound

$$
r^2\le \frac ba(b+ar)^{1-1/n}.
$$

Consequently $r^2\le (b/a)(b+ar)$ suffices at all lengths. The sharp all-length cutoff for these reset channels is open. Theorem 13 converts any sufficient bound at zero to a bound at finite orders. Figure 1 shows the gap for the actual qubit parameters.

## Reproduce the calculation

Run the rational checker with an ordinary Python 3.11 or newer installation. The second script needs NumPy and tests complex matrices and tensor products on up to six qubits.

~~~sh
python3 -I -B exact.py
python3.13 -B numerical.py
~~~

The [separate Lean 4 check](../lean/QubitCapacity/Crossing.lean) covers the two-dimensional spectral calculation in Proposition 1. The determinant limits, operator inequalities and general reduction from the abstract functional calculus are proved on paper.

The paper uses pdfLaTeX with the AMS packages, Latin Modern, geometry, microtype, TikZ, hyperref and bookmark. From this directory run

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
~~~

The output is `build/main.pdf`.
