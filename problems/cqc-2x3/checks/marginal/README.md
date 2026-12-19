# Checks for *Complementary correlations from the qutrit marginal*

[Article](../../paper/marginal.pdf) · [LaTeX](../../paper/marginal.tex) · [Source bundle](../../paper/arxiv/marginal.tar.gz) · [SHA-256 manifest](inputs.sha256) · [Lean 4 coverage](../../lean/Marginal.md)

The proof in the article uses finite rational comparisons and direct three-dimensional matrix algebra. The supplementary programs check the calculations and examples. They require Python 3.10 or later and use only the standard library.

Run from this directory.

~~~sh
python3 -I -B verify.py --replay
python3 -I -B controls.py
python3 -I -B verify.py --compare
~~~

[verify.py](verify.py) compares every named source and its hash with the archive. Replay runs the extracted programs with Python assertions disabled. The checks use explicit exceptions. Use `--build` for a three-pass pdfLaTeX build in a temporary directory, or `--compare` to also check that the generated PDF is byte-identical to the published one on the same installation. The release used TeX Live 2026. All 17 pages were rendered and visually inspected.

## What the computations establish

- [scalars.py](scalars.py) multiplies the series in equation (12), checks the two exceptional low coefficients separately, and checks the curvature bound, numerical enclosures in Section 3, both rows of (29), and the closing inequalities.
- [operator_check.py](operator_check.py) checks the scalar, commutator and matrix identities, including the weighted orthogonality. It eliminates one eigenvalue by the trace, reduces the square of a second by the normalization, and represents the circulant phase by a Laurent variable.
- [examples.py](examples.py) constructs the states in Section 7 and their marginal matrices and measurement tables. It checks positive semidefiniteness, unit trace, ranks, basis projectors and overlaps. Newton identities and a rational series with a tail bound give strict intervals in bits. Exact zero modes contribute zero to the entropy and are subtracted from the tail estimate.
- [controls.py](controls.py) checks zero padding and pure states, rejects negative eigenvalues, a wrong trace and a wrong rank, and checks that conjugation, a polynomial sign error and a changed archive input can be distinguished.

| Joint rank | Qutrit rank | Qutrit purity | Strict interval for $10^{10}G_2$ |
| --- | --- | --- | --- |
| 6 | 3 | $2527/7500$ | $(28239794,28239795)$ |
| 4 | 2 | $1/2$ | $(47219856,47219857)$ |

Both pairs of binary probabilities are $0.7,0.7$. Each qutrit law is nonuniform and each measurement has three distinct conditional means in both examples. The two gaps are positive. The general inequality remains open.
