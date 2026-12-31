# Real-root transfers and separate maxima

A standalone Lean 4 supplement to *Sharp balanced factorization on an interval for polynomials with real zeros*. It proves finite parts of the integer transfer argument in Section 7 and the implication from a signed estimate to a product-of-norms bound in Section 2. The global construction of the signing, the pressure hypotheses, and the sharp asymptotic upper bound are outside this development.

## Integer counts for both sides of a gap

Write \(R>0\) for the length scale. Put the source at zero and the receivers at \(-a,b\), where \(cR/2\le a,b\le LR\). Choose a target decrease \(G\ge0\), a radius multiplier \(C\), and \(0<\tau\le c\). The theorem `RealSplit.two_rays` chooses positive integers \(j,k\) satisfying

\[
 \left|kb-ja\right|\le \frac{\tau R}{20},\qquad
 N\le j+k\le
 \left\lceil 100L/\tau\right\rceil
     \big(N+\lceil8L/c\rceil\big),\qquad
 N=\left\lceil4(G+1)(C+L)^2/c^2\right\rceil.
\]

The move sends \(2j\) units to the left and \(2k\) to the right. At a test on the left at distance \(D\ge a\), its effect on the exponential of the signed log is

\[
 \left(\frac{D-a}{D}\right)^{2j}
 \left(\frac{D+b}{D}\right)^{2k}
 \le \exp\left(\frac{\tau R}{10D}-\frac{ja^2+kb^2}{(D+LR)^2}\right).
\]
It is at most \(\exp(-G)\) for \(D\le CR\). The same integers work on the right after exchanging \((a,j)\) and \((b,k)\). The multiplicative statement includes each receiver, where the real logarithm would be singular. The term with \(\tau\) matters at distant tests. The acceptance file includes an exact example where a positive first-moment residual causes a small increase. Lowering the error at every arbitrarily distant test is not claimed.

The proof derives the integer approximation directly from the finite pigeonhole principle. The bound on the count does not depend on the particular distances within the permitted range. The statement concerns the ideal point transfer. It assumes no root lists and asserts no availability of sign changes near the three locations.

## From a strip bound to separate maxima

For an indexed family of real roots \(t_i\) and a finite set A of indices, the amplitude is the product of distances \(\prod_{i\in A}|z-t_i|\). Repeating a location uses different indices. Two finite lists A and B define a signed log by subtracting the sum for B from the sum for A.

Take any compact test set E with real projection \([-1,1]\) and absolute imaginary part at most one. Suppose M is a positive value of the product on the real interval. At each real projection x assume a height \(0<H(x)\le1\) for which the full product at \(x+iH(x)\) is at most \(eM\). If the signed log lies in \([V,U]\) from that height through one, `RealSplit.strip_to_peaks` gives

\[
     \|A\|_E\|B\|_E\le
       \exp(1+(U-V)/2)\|AB\|_E .
\]

The two maxima are genuinely separate suprema. The proof establishes existence of their maximizing points and lifts them using monotonicity in absolute height. For the choice \(U=L+\log n+\delta,\ V=L-\delta\), the acceptance theorem `strip_power` bounds the squared product by \(e^{2+2\delta}n\,\|AB\|_E^2\). The argument applies whenever the input lists satisfy these inequalities. It does not infer balance of the supplied lists or construct the heights.

## Reproduction

Lean and mathlib are pinned at version 4.19.0. Python 3.9 or newer is sufficient. With Lean managed by elan, run in this directory

~~~sh
lake update
lake exe cache get
lake env python3 -B audit.py
~~~

An environment already containing the pinned toolchain and mathlib on PATH and LEAN_PATH may instead run the last Python command directly. The checker uses a new temporary build directory. It compiles RealTransfers.lean, Acceptance.lean and AxiomChecks.lean with warnings promoted to errors, requires an axiom report for every named theorem, definition and structure written in the first two files, and requires a supplied false ratio to fail. Only the standard Lean axioms propext, Classical.choice and Quot.sound are allowed. The numerical count checks include the two spacings 1 and 2, the simultaneous choice of 268 and 134 units before doubling, and the value \(400/729\) for a smaller example. A successful run verifies the finite statements above.

## Exact finite diagnostics

Run `python3 -B examples.py` for 6,348 exact rational transfer choices and 202 test values, including the two receivers. The count search implements the fractional-part binning and checks the stated moment tolerance for every case. Its largest observed total is 13,015. For the illustrated spacings, the sufficient minimum is 400 and the sufficient upper budget is 83,200. The concrete counts 268 and 134 work throughout both near ranges by the corresponding Lean proofs.

## Supplement

The two-page supplement is in [supplement.pdf](supplement.pdf). The [source archive](arxiv/supplement.tar.gz) includes the TeX file at its root and the formal sources and diagnostics in `anc/`. In the extracted archive run the Lean and Python commands from that subdirectory. The complete source package is unsubmitted. In the checkout run `python3 -B build.py --match` with pdfLaTeX to compare an isolated three-pass build against the included PDF, or compile supplement.tex directly. Exact PDF matches require a compatible TeX distribution and fonts.
