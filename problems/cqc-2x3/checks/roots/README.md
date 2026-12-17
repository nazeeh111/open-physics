# Checking the two qutrit covariance certificates

These calculations support [Hellinger distance and an entropy remainder for two qutrit measurements](../../paper/roots.pdf). From the [problem directory](../../README.md), use Python 3.10 or later. The calculations require only the standard library.

```sh
python3 -I -O -B checks/roots/verify.py --replay
python3 -I -O -B checks/roots/alternate.py
python3 -E -s -O -B checks/roots/controls.py
```

* [verify.py](verify.py) checks the [hashes](inputs.sha256), the exact member list, regular file types and byte equality between the [archive](../../paper/arxiv/roots.tar.gz) and the [TeX source](../../paper/roots.tex) with four ancillary files. The replay runs the two programs in a temporary copy extracted from the archive.
* [grams.py](grams.py) expands the identities in Section 7 using Weyl multiplication and integer arithmetic. It compares every coefficient, including those that must vanish. It checks positive semidefiniteness of all 14 stored matrices by integer Schur complements, checking a zero pivot for a zero row. [coupled.json](coupled.json) gives ranks 10, 11, 11, 12, 9, 10, 10, 11. [angular.json](angular.json) gives ranks 20, 21, 22, 11, 10, 10.
* [example.py](example.py) bounds the five quantities in Section 6 with rational intervals. For this full-rank example the estimate without the commutator term is negative. Including the term proves the quantum mutual information exceeds the sum of the two measured informations by more than $7\cdot 10^{-6}$ nats, or $7\cdot 10^{-6}/\log 2$ bits with the natural logarithm in the denominator.
* [alternate.py](alternate.py) starts from the same two data files. It acts directly on the coordinate vectors and tests the coefficients of the characteristic polynomials of the negatives of the symmetric matrices. This gives a second verification of both polynomial identities, positive semidefiniteness and ranks.
* [controls.py](controls.py) requires rejection of a changed scale and a negative pivot in each data file, and of five damaged or malformed archives.

For a three-pass pdfLaTeX build of the extracted [source bundle](../../paper/arxiv/roots.tar.gz) with shell escape disabled, run

```sh
python3 -I -O -B checks/roots/verify.py --replay --build
```

Use `--compare` in place of `--build` to require the checked-in PDF bytes as well. These can vary with the TeX distribution and fonts. The option `--pack PATH` writes a new archive at an unused path and checks that copy. The [Lean scope](../../lean/Roots.md) identifies the formalized steps and the hypotheses they require. The sign of the general qubit–qutrit gap is still open.
