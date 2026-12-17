# Checking the bias threshold and uniform excess bound

[Paper](../../paper/biases.pdf) · [TeX](../../paper/biases.tex) · [Source archive](../../paper/arxiv/biases.tar.gz) · [Lean scope](../../lean/Biases.md)

In this directory, using Python 3.10 or later, run

```sh
python3 -I -B verify.py
python3 -I -B verify.py --replay
python3 -I -B verify.py --compare
```

The first command checks the [input hashes](inputs.sha256), archive paths, types and bytes. The second runs all nine checks from the extracted source. Each uses only the standard library and requires assertions. The last compiles the extracted source three times with pdfLaTeX and compares it byte for byte with the included PDF. Use `--build` for a log check without a byte comparison on a different TeX installation. To reproduce the deterministic source bundle, pass `--pack` with a new output path. The TeX engine never needs shell escape.

## Two independent scalar certificates

[verify_cap.py](verify_cap.py) establishes both finite tests of Lemma 4.1. The calculations use integer numerators with directed rounding and a fixed denominator. The comparison on the circle uses a finite radial polynomial with a convex omitted tail. The logarithms of the two coordinate terms are bounded directly, with the endpoint values assigned by continuity.

[independent.py](independent.py) uses its own arithmetic. It checks the trace and determinant, uses a different series for logarithms and verifies the family of tangent inequalities by endpoint interpolation using a second derivative bound. The two traversals have different subdivisions.

| Program | Curvature boxes | Maximum depth | Squares for supporting planes | Maximum depth | Chord intervals |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 13,971 | 24 | 4,033 | 11 | 1,085 |
| Independent | 12,733 | 12 | 4,017 | 11 | 1,169 |

The counts include the initial region and all subdivisions. The supporting plane result follows from the two tests by the segment argument in Section 4. The separate input from Lemma 2.1 of the Hellinger paper is checked in [the qutrit covariance package](../roots/README.md).

## Controls and examples

[control.py](control.py) changes the independent calculation to a truncation at 32 terms in memory and verifies rejection. At $(977/1000,213/1000)$ the Hessian determinant is between $-10.357$ and $-10.356$ with 32 terms and between $46.466$ and $46.467$ with 80 terms. This is a failure of the shorter truncation.

[examples.py](examples.py) checks the full-rank qubit–qutrit example at the cutoff with Fourier and standard qutrit bases. It constructs the complex matrix over rational pairs, checks its marginals and conditional means, and bounds each entropy using a trace recurrence and an explicit remainder. It also checks the entropy calculation of the separate dimension-four comparison using the spectrum derived in Section 5, with four exact zeros omitted. In nats, with $G$ the quantum mutual information minus the two measured values, it gives

```math
1442485 < 10^{10}G < 1442486\quad(2\times3),\qquad
8692646 < -10^{10}G < 8692647\quad(2\times4).
```

The second calculation uses a four-dimensional record. The sign in dimension two by three outside the proved cases remains open.

## A uniform bound below $1/300$ bit

[Theorem 1.2](../../paper/biases.pdf) uses 34 pairs of planes. [planes.txt](planes.txt) gives 120 integers per row in the order of Section 6.2. Run the following from this directory for just the new estimates.

```sh
python3 -I -B ceiling.py
python3 -I -B alternate.py
python3 -I -B orientations.py
python3 -I -B limit.py
python3 -I -B obstruction.py
```

| Coverage | [ceiling.py](ceiling.py) | [alternate.py](alternate.py) |
| --- | ---: | ---: |
| Lower bounds for all 68 planes on the disk | 21,520 squares | 8,016 rectangles |
| Upper tests at every possible mean outside the bias theorem | 3,681 squares | 8,109 rectangles |

Both counts include internal nodes. The first program uses a series for the inverse hyperbolic tangent, expands the mixed term and subdivides squares in four. The independent check bounds logarithms by the one-sided power series, keeps the positive squares together, uses two separate tangents to sections of the disk function and bisects rectangles. It checks the whole first quadrant, counting area separately for each plane on the disk and once for the mean region. Both scripts verify eligibility of all coefficients with integer or rational arithmetic.

[orientations.py](orientations.py) checks three deliberate errors. Reversing the mixed sign in the first plane of row 8 fails at $(5/16,-14/16)$. Exchanging just the positive or just the negative weight profile in the second plane of row 6 fails at $(1,0)$ or $(3/16,15/16)$ respectively.

## What the auxiliary estimate cannot prove

[limit.py](limit.py) verifies Proposition 7.1 with rational series and upper chords for both integrands. In units of $10^{-9}$ nats it gives upper bounds of $-3981056$ for the initial contribution, $1501623$ for the first integral and $243769$ for the second integral. It also verifies the quadratic discriminant and the two-ray bound for the conditional state.

[obstruction.py](obstruction.py) uses pairwise differences for variances, a second mesh, the maximum of the weight on each interval and the spectrum of the difference of two projections. The conditional difference would have to be $3880493/4280335>\sqrt{2/3}$. Both checks rule out a common state for the two laws. The limitation concerns the lower bound from equation (18), even after optimizing its coefficients. It gives no counterexample to the conjecture.
