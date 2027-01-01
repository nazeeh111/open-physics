# Universal weights and analytic discs for quantum channel transitions

[Paper](main.pdf) · [LaTeX](main.tex) · [Rational certificate](exact.py) · [Matrix checks](numerical.py) · [Qubit problem](../README.md)

**Open Physics · Research draft · 1 January 2027**

A noisy channel may preserve a transition between two inputs even when the final output is very unlikely on the initial input. How large can the squared transition amplitude be compared with those two ordered probabilities?

The marking exponent $\sigma$ is the largest $r$ for which $G\le P^{1-r}W^r$ on every finite block. Here $G$ is the squared amplitude. The costs $P$ and $W$ measure the two orders of a matrix and its adjoint in the same output state.

**At total Pauli error $4873/20000$ the unassisted capacity sign remains open.** Theorem 5 excludes three regions for the marking exponent, feedback cost $\beta$ and Bell exponent $\xi$. Each row assumes its first column.

| If | Then | And |
| --- | --- | --- |
| $\sigma\ge 0.220$ | $\beta>0.223$ | $\xi>223/1223$ |
| $\sigma\ge 0.230$ | $\beta>0.239$ | $\xi>239/1239$ |
| $\sigma\ge 0.231$ | $\beta>0.2405$ | $\xi>481/2481$ |

The feedback cost counts backward bits per reliable distilled ebit, with free forward communication. The Bell exponent measures how quickly the best decoded Bell score falls with the message dimension when the number of uses is unrestricted. The existing upper bound $\sigma<0.231249261134$ does not establish any premise in the table.

## How to use the results

- **Compare many different signals.** Theorems 1 and 2 give one or two real weights shared by every experiment. Each experiment with positive costs supplies a linear inequality after taking logs. An inconsistent list rules out the proposed all-block bound.
- **Test a proposed boundary.** Suppose every finite power sends each pure input to a positive definite receiver state, as in the interior depolarizing family. Theorem 6 gives $\sigma$ as the largest diagonal parameter passing the one-sided matrix test. Proposition 7 bounds the threshold $\tau$ for violations of the two-sided test. At zero capacity $\sup_a L(a)\le\tau\le\sigma$, where each $L(a)$ comes from a two-variable feasibility problem.
- **Keep the original matrix dimensions.** Theorems 8 and 12 replace repetitions of a fixed experiment by quadratic minimization on a circle. Under the same full-rank assumption and for $0<r,s<1$, Corollary 13 gives a single matrix inequality for all targets at a fixed source. The order of three matrix values around the circle matters. Figure 1 gives a two-dimensional example.
- **Check a proposed limiting argument.** Theorem 15 treats channels whose Kraus operators span the full matrix space. Exact equality makes the first-order asymmetric comparison automatic. Proposition 16 controls the defect at a fixed length. Its constants deteriorate exponentially, leaving the growing-length question open.

The disc formulation removes repetitions of a fixed signal from its test. A statement about the whole channel still ranges over all initial blocks and sources.

## Verification

Run in this directory with assertions enabled. The first command needs only Python 3.11 or later. The second needs NumPy and was tested with Python 3.13.

~~~sh
python3 -I -B exact.py
python3.13 -B numerical.py
~~~

The rational certificate checks the three margins in Theorem 5 using integer square roots and integer comparisons of rational powers. It also checks a larger reference weight that escapes the same obstruction. Its last line is `All rational comparisons and the negative control passed.`

The numerical checks use the specified Pauli channel and seeded complex data. They exercise the Gaussian reference contraction, finite coherent marks, the mixed-source formula, noncommuting choices of lengths, both defect estimates and the fixed-length inequality. They also check the Hardy minimization on polynomial matrix factors, the two limiting arrangements in Figure 1, all nine matrix costs, and the transpose in Corollary 13. Dropping the reflection or the transpose must change the answer. The last line is `All finite numerical checks passed.`

These finite calculations supplement the mathematical arguments. They do not verify an all-length capacity sign. This draft has not been externally peer reviewed.

## Rebuild the PDF

The reference build used pdfLaTeX in TeX Live 2026 with AMS-LaTeX, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark. The figure and bibliography are in `main.tex`.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
~~~

The output is `build/main.pdf`. Check the third log for warnings, missing references and layout problems. Matching PDF bytes also requires matching TeX and font versions.

## Dependencies

The [transition paper, Section 5](../transition/main.tex) supplies the pure overlap comparison and the zero-capacity implication for the two-sided finite test. The [feedback paper, Theorems 2 and 8](../feedback/main.tex) supplies the operational effect characterization and the relation between feedback and Bell exponents. The [marks paper, Section 3](../marks/main.tex) gives the angular upper bound at the proposed noise. The analytic input to the disc theorem is the classical polynomial hull result in [Drinovec Drnovšek and Forstnerič, Corollary 1.4 and its preceding discussion](https://arxiv.org/pdf/1104.3968#page=3).
