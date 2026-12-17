# Checks for *Complementary correlations near two fair qubit readouts*

[Paper](../../paper/central.pdf) · [LaTeX](../../paper/central.tex) · [Bundled source](../../paper/arxiv/central.tar.gz) · [Input hashes](inputs.sha256) · [Lean 4](../../lean/Central.md) · [Proof scope and credit](../../README.md)

Theorem 1.1 covers every rank if the probability of the positive outcome in each qubit setting lies in $[9/20,11/20]$. It allows any conditional means consistent with the state. The unrestricted sign remains open.

## Reproduction

From the [problem directory](../../README.md), using the Python 3.10 or later standard library, run

~~~sh
python3 -I -B checks/central/verify.py --replay
python3 -I -B checks/central/controls.py
python3 -I -B checks/central/direct.py --spectrum
python3 -I -B checks/central/verify.py --build
~~~

The verifier checks the archive member list, exact file contents and SHA-256 hashes. The first command runs the three ancillary programs in an empty extraction. The second tests singular and indefinite inputs, malformed data and a one-unit change in each of the three matrices. The third independently checks the matrix identity and characteristic polynomials. Omit `--spectrum` for the identity alone. The last command runs pdfLaTeX three times without shell escape. Use `--compare` to require a byte-identical PDF with the same TeX setup. All 14 pages were rendered and visually inspected. The release build used TeX Live 2026.

## Coverage

- [certificate.py](certificate.py) and [grams.json](grams.json) certify Lemma 5.1. The direct trace expression and averaged quadratic forms have 5,079 coefficient positions in the subtraction. Every difference reduces to zero on the two centering equations. Fraction-free elimination checks each sign, zero row and exact division. Each $75\times75$ matrix has 64 positive pivots and 11 zero pivots.
- [direct.py](direct.py) reconstructs the target with ordinary $3\times3$ matrix operations over polynomials with coefficients in $\mathbb Q(\omega)$, $\omega^2+\omega+1=0$. It solves the two centering conditions for the identity coefficients of the observables and clears powers of $\operatorname{tr}(T^2)$. This gives a second zero residual. The optional spectral check computes the characteristic polynomial of each real symmetric numerator. The nonzero coefficients alternate up through the elementary symmetric function of order 64. The remaining 11 vanish. The polynomial has no negative real root, so the rank and positive semidefiniteness follow.
- [scalars.py](scalars.py) checks the constants in the reciprocal supporting plane, the real sixth-degree estimate, the polynomial integral and the closing bounds using rational arithmetic.
- [examples.py](examples.py) checks the measurement projectors, their overlaps, positivity by construction, trace and exact ranks of the states and marginals, and the two strict entropy intervals in Section 7. The rank-four state has two exactly zero eigenvalues. They contribute no entropy and are removed from the tail bound. A comparison in dimension $2\times4$ gives the opposite sign.

The moment inequalities, analytic estimates and limiting arguments are proved in the paper. The scripts do not depend on floating-point eigenvalues.
