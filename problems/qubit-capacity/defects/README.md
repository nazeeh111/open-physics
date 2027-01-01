# How many qubits fit in a fixed number of defects?

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Exact checks](exact.py) · [Numerical checks](numerical.py)

**Open Physics · Research draft · 1 January 2027**

At each site the receiver holds a qubit B. Two more qubits C and F form the environment. A local test asks whether the triple is in the range of the symmetric cloning isometry in equation (1). A failed test counts as one defect. The tests can be made simultaneously, and their outcomes can be correlated.

**With at most one defect in every outcome, only one exact qubit can be stored, and it must occupy a fixed receiver site.** The number of available sites makes no difference. Even with arbitrarily many defects allowed, storing one exact qubit requires at least a quarter of a defect on average. The paper determines all states attaining that minimum.

An exact message of dimension $d$ requires the $d$-dimensional reference and all sites together to be in a pure state. The receiver alone must be able to recover its half of a maximally entangled pair with the reference perfectly. This is a condition on a state of all the sites. There is no assumption that an encoder can prepare that state through the channel. All logarithms below are natural.

## Bounds and hypotheses

| Hypothesis | Conclusion | Paper |
| --- | --- | --- |
| Every outcome has at most $k$ defects. The channel has full Choi rank and receiver dimension $b$. | $d\le b^k$. Equality localizes the whole logical algebra on $k$ fixed receiver sites. | Theorems 1 and 2 |
| Symmetric cloning test, any mean defect count $\varepsilon$ | $\varepsilon\ge (d-1)/(2d)$. For $d=2$ all minimizers have one fixed message site. | Corollary 4 |
| The environment spectrum is uniform on its support | $\log d\le8\varepsilon$. Two quantitative versions allow nonuniform spectra. | Theorem 5 |
| The receiver marginal is a product, with arbitrary spectrum | $\log d\le9(\log5)\varepsilon$. A more general bound uses the correlations of each qubit with the remaining qubits. | Theorem 7 |

The last three rows use the symmetric cloning test. The dimension bound in the first row covers arbitrary finite input and environment dimensions, including nonminimal dilations. It also applies to the qubit depolarizing channel with total Pauli error probability $q=4873/20000$. For that channel and dimension $2^k$ under the cutoff $k$, the minimum mean defect count is $kq$.

Proposition 6 treats **arbitrary mixed states** on the triples. Choose one pure passing vector at each site. If the finer tests of these individual vectors fail a mean of $m$ times, then

$$
S(B^n)-S(C^nF^n)\le 3(\log 5)m .
$$

This applies, for instance, to any superposition or mixture with one excitation about a fixed product of pure passing vectors. The rank-two tests alone may all pass even when the finer tests fail extensively.

**The general mean bound remains open.** The paper does not rule out an unbounded ratio of positive entropy advantage to mean defect count for arbitrary states. It gives necessary conditions for such behavior among exact codes. It does not decide the unassisted quantum capacity at $q=4873/20000$.

## Why a cutoff gives a sharp answer

An injective linear map on each environment turns the passing space into a free input factor and a fixed Bell pair. After contracting the free factors, each word becomes a matrix built from terms acting on at most $k$ sites. A nonzero term of largest support can be isolated as a scalar multiple of an identity submatrix. This gives a rank lower bound of $b^{n-k}$ for every word, while the receiver supports of different words are orthogonal. At equality these same submatrices force the full logical algebra to act on a single fixed set of sites.

The linear map is used only for this algebraic argument. Its condition number for the symmetric cloner grows as $3^n$. Discarding a small probability of higher counts can therefore change the conclusion of the rank argument.

## Reproduce the finite checks

From this directory use Python 3.11 or later with assertions enabled. The first command uses the standard library. The second also uses NumPy.

~~~sh
python3 -B exact.py
python3 -B numerical.py
~~~

- **Rational arithmetic** checks the local isometry and its inverse representation, the Bell contractions, the Pauli sums, the leakage spectrum at the cloning point and the reduced spectra at four rational noise values. It checks the two Bell tests for dimensions 2, 3, 4 and 7 and scalar submatrices for receiver dimensions 2, 3 and 4. Negative controls reverse a conjugation and add a higher-degree term.
- **Direct matrix calculations** test 14 channel and cutoff combinations, including nonminimal environments, and nine codes attaining the dimension bound. They check 16 exact codes with varying spectra, 12 mixed ensembles about product vectors, four sharp binary inequalities and 18 logarithmic Sobolev inequalities with three independently rotated local reference states. The seed is 20270101. Comparisons use absolute and relative tolerances of $3\times10^{-10}$ or an additive tolerance in one-sided inequalities.

These tests check finite calculations. The proofs for arbitrary length and the classification of equality cases are in the paper.

## Rebuild the paper

Use TeX Live with pdfLaTeX, AMS-LaTeX, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -halt-on-error -file-line-error -interaction=nonstopmode -no-shell-escape -output-directory=build main.tex || exit 1
done
~~~

The paper is written to **build/main.pdf**. Check the final log for missing references and layout warnings.

## Mathematical sources

- The [qubit degree–rank bound](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Quantum/Algebra/Pauli/PauliDegreeRank.html) is the binary case of Lemma 3. The proof in the paper works in all receiver dimensions.
- [Beigi, Datta and Rouzé, Theorems 21, 24 and 25](https://arxiv.org/pdf/1804.10100v2) give the positive order-two logarithmic Sobolev inequality. The appendix derives the exact form used here from [King, Theorem 1](https://arxiv.org/pdf/quant-ph/0302069) at Schatten orders at least two. The argument uses no estimate at negative orders.
