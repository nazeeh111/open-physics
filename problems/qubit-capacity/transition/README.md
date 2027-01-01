# Positive quantum capacity at total Pauli error 0.2214489

[Read the paper](main.pdf) · [LaTeX](main.tex) · [Rational calculation](exact.py) · [Full interval replay](../checks/strip/README.md) · [Qubit problem](../README.md)

**Open Physics · Research draft · 1 January 2027**

The qubit depolarizing channel can transmit unknown quantum states at a positive rate at **22.14489% total Pauli error**, with independent uses and no assistance. Equivalently, if $q_*$ is the first zero of its quantum capacity as the noise increases, then

$$
0.2214489 < q_* \le \tfrac14 .
$$

We use the convention that each of $X,Y,Z$ occurs with probability $q/3$. The channel leaves the state alone with probability $1-q$. The upper bound comes from antidegradability at the cloning threshold.

[![Current lower bound for depolarizing noise, with the separate joint threshold and the open point at 0.24365](threshold.png)](threshold.tex)

This improves [Luqman Osman's many-repetition lower bound](https://github.com/frostlinex/depolarizing-capacity-threshold/tree/334810e18dd136fb2a8a469a902c8b6b2b7b6043) by about $7.68\times10^{-7}$ in total error probability. It gives no practical block length or rate. **The unassisted sign at 0.24365 remains open.**

## How two tests give a capacity result

The two calculations meet at a single exponent $s=0.00886863$. Neither test alone establishes the bound.

1. **Preserve a transition.** Theorem 2 uses four observables on a repeating three-qubit block. Two collective momenta affect the phase of the transition. The first acting alone misses the target. The second still contributes even when its conjugate position is very noisy.
2. **Rule out that transition at zero capacity.** Theorem 6 and Proposition 7 convert a family of analytic tests into a finite matrix inequality. The argument admits different channels on the two parts of the experiment. Sections 6 and 7 apply it to the same physical channel on both parts. A spin sector of a large block then gives a strict contradiction to zero capacity.
3. **Return to finite blocks.** Each strict comparison survives at some finite length. Positive coherent information on one such block remains positive under sufficiently small changes of the error probability. This gives the strict lower bound on $q_*$.

For the first test, an observable $X$ at the output of a channel block $F$ has two costs on a unit input $u$,

$$
P=\langle u,F^*(X^\dagger X)u\rangle,\qquad
R=\langle u,F^*(XX^\dagger)u\rangle .
$$

The adjoint $F^*$ pulls the observable back to the input. The successful transition to another unit letter $v$ satisfies $|\langle v,F^*(X)u\rangle|^2>P^{1-s}R^s$. This follows when $s$ exceeds the angular threshold in the table.

| Test on the same seed | Threshold, rounded |
| --- | ---: |
| Both momenta in the limit | 0.008868620257 |
| Both momenta at fixed widths $10^{-12}$ | 0.008868620277 |
| First momentum alone | 0.008914692530 |

For the second test the four one-sided bounds in Section 7 give a strict margin of more than $2.29717\times10^{-7}$. This is a difference of exponents in a proof by contradiction.

## Reproduce both sides

Run from this directory with assertions enabled. The first two checks need only Python 3.11 or later.

```sh
python3 -I -B exact.py
python3 -I -B certificate.py
```

The first script computes both commutator and noise matrices by the bitwise channel action and independently by all 64 Pauli conjugations. Integer square roots, rational bounds on angles and determinants at fixed widths verify the transition. Reversing the midpoint phase is a negative control. The second script checks consistency with the [recorded run](../checks/strip/replay.txt) and the exact arithmetic behind the four printed bounds.

For the full proof replay, see the [C++20 and MPFR prerequisites](../checks/strip/README.md). From here run

```sh
python3 -I -B ../checks/strip/verify.py > strip-run.txt
python3 -I -B certificate.py --replay strip-run.txt
```

The input profile, wave coefficients and boundary corrections are included. The script checks all 131,072 height intervals. It does not require the optimizer or a separate checkout. The direct replay is slower than the rational checks.

The optional command `python3.13 -B numerical.py` needs NumPy. It recovers the rounded directions from a five-dimensional search and compares 96 finite ordered products to their collective limit, including reversed-phase controls. The search noise 0.2214486 only proposes the observables. The proof checks them at 0.2214489.

## Scope and credit

The argument builds on [Goel's collective construction](https://doi.org/10.5281/zenodo.25162753) and [Osman's spin, angular and interpolation methods](https://doi.org/10.5281/zenodo.25725724). The two-mode criterion, finite matrix formulation, new integer data and independent interval implementation are documented in the paper and companion checks. The limiting and capacity arguments are mathematical proofs. The [Lean library](../lean/README.md) verifies the finite angular inequalities and the three-majorant argument under the specified group and Fourier hypotheses. The full argument has not been formalized in Lean or externally peer reviewed.

## Rebuild the paper

Use pdfLaTeX with AMS-LaTeX, Latin Modern, geometry, booktabs, xcolor, hyperref and bookmark. All figures and references are in `main.tex`. The reference build used TeX Live 2026.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
~~~

The output is `build/main.pdf`. Check the third log for unresolved references and layout warnings. The guide uses a separate [TikZ chart](threshold.tex). Compile it with pdfLaTeX and render the single page with `pdftoppm -png -singlefile -r 240 threshold.pdf threshold`.

[Moment and Bell exponents](../marks/README.md) · [Related results](../PRIOR.md)
