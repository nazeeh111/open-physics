# How many copies suffice for a polynomial spectral window?

[Paper](copies.pdf) · [Complete source archive](arxiv/copies.tar.gz) · [Formal lower bound](lean/README.md)

Suppose the only input is independent copies of an unknown density matrix $\rho$. The measurement may act on every register at once. The target is the sum of a polynomial evaluated on the eigenvalues of $\rho$. The degree-132 example is

$$
 T(\rho)=\frac{16^{64}}{15^{60}}
              \operatorname{Tr}\big(\rho^{124}(I-\rho^2)^4\big).
$$

**The minimum lies between 1,692,801 and 1,693,300 copies, inclusive.** The tolerance is absolute error 0.01 with probability at least 95%, uniformly in the state and finite dimension. Section 5 contains a self-contained finite argument. Figure 1 shows the test states. Figure 4 compares the certified interval with two asymptotic predictions.

| Copies | What the evidence establishes |
|---:|---|
| 1,692,800 or fewer | Every joint measurement fails on at least one of 17 diagonal qubits. The lower bound has two separate arithmetic checks. One is a Lean proof starting from positive measurement effects and the trace rule. |
| 1,692,801 to 1,693,299 | The calculations here leave these counts undecided. |
| 1,693,300 | Measure a Schur–Weyl partition, keep its longest row and use 48 fresh random bits in a short classical calculation. This suffices even when the state is not a qubit. |

The motivating parallel signal transformation has four slots of degree 16. Its usual implementation requires a signal encoding in addition to the state. This paper concerns a different experiment. It does not quantify the gate, communication or memory costs of a joint Schur measurement. A trial with four copies, a single state copy and a call to a signal unitary are different resources.

## What the general results say

Take $f(x)=c_0 x^a\prod_{j=1}^k(1-x^{s_j})$ with positive integer powers, $a\ge\sum s_j$ and $c_0>0$. Let $\tau$ be its peak on $[0,1]$. For a spectrum $(\lambda_i)$, draw index $i$ with probability $\lambda_i$. Write $V_*$ for the supremum of the variance of $f'(\lambda_i)$ over finite spectra. Let $z_\delta$ be the usual two-sided normal quantile containing mass $1-\delta$.

- The minimum copy count for absolute error $\eta$ is asymptotic to $z_\delta^2 V_*/\eta^2$ as $\eta/\tau\to0$. This holds uniformly in the window and in failure probabilities $0<\delta\le\delta_0<1$ for each fixed $\delta_0$.
- For the shapes in Theorem 4.1, a pair of eigenvalues suffices to compute $V_*$. The ensuing remark gives a wider criterion and an example where the supremum is never attained.
- For a fixed response satisfying the conditions in Section 6 and fixed confidence, the second term is $-2 z_\delta V_*\sqrt\kappa/\eta$. Here $\kappa$ measures how quickly the variance drops away from the hardest target. The remainder stays bounded as $\eta$ tends to zero. Its constant is unspecified.

For the degree-132 case the leading term alone is about 1,737,737. Taking both terms gives about 1,692,470. That is **below the rigorous lower endpoint**. The finite interval has its own proof.

## Run the estimator and verify the bounds

Use Python 3.12 with the standard library. Start in this directory or in `anc/` in the extracted archive. The first command specifies a possible observed row and two 24-bit integers to reproduce one output. Omit `--coins` for a new draw. The supplied integers are for testing. The guarantee uses independent uniform random integers.

~~~sh
python3 -BSO software/row_estimate.py 1663800 --coins 12 148595
python3 -BSO software/row_tests.py
python3 -BSO software/row_bounds.py
python3 -BSO software/row_lower.py
python3 -BSO software/row_upper.py
~~~

The example returns 506969526753222954 in units of $10^{-18}$. The code performs the scoring after a measurement. It does not generate a partition from a state.

[Small binomial tests](software/row_tests.py) check 396 exact mass comparisons and 20 invalid cases. [Derivative and outer-range checks](software/row_bounds.py) cover the deterministic bounds used away from and inside the narrow region of high risk. [The lower calculation](software/row_lower.py) sums downward-rounded overlaps for the 17 qubits. [The upper verifier](software/row_upper.py) checks the stored [thresholds](cases/thresholds.json) at 8,468 vertices and bounds the interpolation error on all 8,467 cells. The largest certified upper bound in this region is below 0.049994111348, in cell 3139 using one-based cell numbering. None of these checks infers a maximum from a sampling grid alone.

For a resumable run use disjoint half-open cell ranges. The commands below both verify their common vertex. Full coverage requires all cells and the outer-range checks. The last command shows how to regenerate an entire fresh table. Use a new output path. Only that optional search uses floating point to suggest thresholds. All accepted thresholds are tested by integer inequalities.

~~~sh
python3 -BSO software/row_upper.py --start 0 --end 4000
python3 -BSO software/row_upper.py --start 4000 --end 8467
python3 -BSO software/row_upper.py --search --save regenerated.json
~~~

The separate [Lean instructions](lean/README.md) use Lean 4.19 and Mathlib v4.19.0. They cover only the exclusion of all copy counts up to 1,692,800. The coverage theorem for the upper endpoint and the asymptotics remain mathematical arguments with the finite checks specified above.

## Compute the constants

~~~sh
python3 -BSO software/envelope_make.py cases/window.json --bits 48 > window-proof.json
python3 -BSO software/envelope_read.py cases/window.json window-proof.json --bits 48
python3 -BSO software/envelope_examples.py --again
python3 -BSO software/curvature.py
python3 -BSO software/figures.py
~~~

[The input](cases/window.json) uses integer `a`, a nonempty list `powers` and a positive numerator and denominator under `scale`. The program checks the sufficient condition $(a-k)(a-k-1)\ge 2k$ of Theorem 4.1, with $k$ the length of the list. The wider criterion in the remark is outside its interface. The [generator](software/envelope_make.py) and [reader](software/envelope_read.py) use separate polynomial expansions. The reader verifies two complete subdivision trees and encloses the maxima with relative width at most $2^{-48}$ at this setting. Each output pair of numerators shares a denominator equal to two raised to the indicated power. The full example suite regenerates ten certificates and rejects 27 altered requests or proofs.

[The curvature check](software/curvature.py) verifies the coefficient signs, critical point, normal quantile and the numerical intervals in Section 7. [The figure check](software/figures.py) compares the generated data with the TeX sources. None of the numerical programs requires a network connection.

## Build the paper

After extracting the archive, run pdfLaTeX on `copies.tex` three times without shell escape, from the archive root. The data and code are under `anc/`. In the repository, `python3 -BSO build.py --write` regenerates the source archive and PDF after two clean builds agree. Run `python3 -BSO build.py --match` for a byte comparison on the same TeX distribution. The bibliography and all four figures are part of the source.
