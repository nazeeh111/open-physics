# Complementary correlations near a pure marginal

[Paper](../../paper/lift.pdf) · [Source package](../../paper/arxiv/lift.tar.gz) · [Lean coverage](../../lean/Lift.md)

## Reproduction

Run from this directory. The exact test needs Python 3.10 or later. The independent numerical test uses `Decimal.ln` in Python 3.11 or later. Both use only the standard library.

~~~sh
python3 -IB replay.py
python3 -IB direct.py
python3 -IB bundle.py --replay --build
~~~

The third command verifies the archive, extracts it in a temporary directory, repeats both tests and runs pdfLaTeX three times with shell escape disabled. Add `--compare` for a byte comparison against the checked-in PDF. This also requires the same TeX and font versions. With no flags `bundle.py` verifies the names, file types and contents alone. The independent archive contains `lift.tex`, `anc/replay.py` and `anc/direct.py`. From its extracted root run `python3 -IB anc/replay.py`, `python3 -IB anc/direct.py` and `pdflatex -no-shell-escape lift.tex` three times.

## What is checked

[replay.py](replay.py) reconstructs the orientation polynomials coefficient by coefficient, verifies the weighted Hessian comparison and checks the constants in the estimates. It uses integer square roots with scale $10^{36}$ and the logarithm remainder in Section 8.4. The lower bounds on the four corner values of $10^8G/d$ in nats, rounded down to integers, are 3,823,916, 1,727,537, 6,693,355 and 2,058,671. The rank-two case uses two choices of reference.

For the five states of Section 8.1 the integer $n$ below satisfies $n<10^9G_2<n+1$ with $G_2$ in bits.

| $d$ | $e$ | Joint rank | $n$ |
|---|---|---|---|
| $3/40$ | 0 | 2 | 371250915 |
| $1/20$ | $1/400$ | 6 | 257285184 |
| $1/24$ | $1/160$ | 6 | 198642051 |
| $1/40$ | $1/100$ | 6 | 94926421 |
| $1/200$ | $1/250$ | 6 | 9035393 |

Exact zero probabilities and eigenvalues contribute zero in the interval calculation. Any other interval must have a positive lower endpoint before logarithms are taken. [direct.py](direct.py) independently builds the six-dimensional matrices and both product bases with 80-digit arithmetic. It checks orthonormality, overlaps, partial traces, spectral power sums and entropy intervals from the Born probabilities. This second calculation is a numerical cross-check.

The paper proves the entropy inequalities and the reductions to these scalar checks. No counterexample is reported. The general sign remains open.
