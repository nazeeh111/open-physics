# Checking the bias threshold

[Paper](../../paper/biases.pdf) · [TeX](../../paper/biases.tex) · [Source archive](../../paper/arxiv/biases.tar.gz) · [Lean scope](../../lean/Biases.md)

In this directory, using Python 3.10 or later, run

```sh
python3 -I -B verify.py
python3 -I -B verify.py --replay
python3 -I -B verify.py --compare
```

The first command checks the [input hashes](inputs.sha256), archive paths, types and bytes. The second runs all four checks from the extracted source. Each uses only the standard library and requires assertions. The last compiles the extracted source three times with pdfLaTeX and compares it byte for byte with the included PDF. Use `--build` for a log check without a byte comparison on a different TeX installation. To reproduce the deterministic source bundle, pass `--pack` with a new output path. The TeX engine never needs shell escape.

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
