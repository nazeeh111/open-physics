# Checks for *Complementary correlations with small conditional signals*

[Paper](../../paper/signals.pdf) · [LaTeX](../../paper/signals.tex) · [Bundled source](../../paper/arxiv/signals.tar.gz) · [Input hashes](inputs.sha256) · [Scope and credit](../../README.md)

The article proves sufficient tests for the sign of the information gap on a qubit and a qutrit, with no rank restriction. It also proves the sharp coefficient $1/9$ in a qutrit operator inequality. The unrestricted sign remains open.

## Reproduction

Run from the [problem directory](../../README.md) with Python 3.10 or later and the standard library.

```sh
python3 -I -B checks/signals/verify.py --replay
python3 -I -B checks/signals/controls.py
python3 -I -B checks/signals/verify.py --build
```

The verifier checks the set of archive members, their exact bytes and the SHA-256 manifest before using them. The first command runs all three computations from a fresh extraction. The second exercises the matrix tests and corrupts each of the three blocks separately in temporary files. The third command runs pdfLaTeX three times on the extracted manuscript with shell escape disabled. Add `--compare` to require a byte-identical PDF on the same TeX installation. All 20 pages were rendered and visually inspected. The release build used TeX Live 2026.

For the archive alone, extract the files into an empty directory. Run the following commands from its root.

```sh
python3 -I -B anc/sharp.py
python3 -I -B anc/series.py
python3 -I -B anc/examples.py
pdflatex -no-shell-escape -halt-on-error signals.tex
pdflatex -no-shell-escape -halt-on-error signals.tex
pdflatex -no-shell-escape -halt-on-error signals.tex
```

## What each calculation establishes

* [sharp.py](sharp.py) and [sharp.json](sharp.json) verify the identity in Section 2. All 4,991 accumulated coefficient positions reduce to zero under the two centering equations. Symmetric integer elimination verifies that each of the three matrices of order 75 is positive semidefinite of rank 63. The paper gives a rank-two equality case.
* [series.py](series.py) expands the ordered products through degree 13. It checks the first four degrees, the grouped expression in degree six, rational upper bounds on the nine higher degrees and the final matrix signs. The analytic estimate for the infinite tail is in Section 5. All sign decisions use exact arithmetic. Decimal diagnostic values are for display.
* [examples.py](examples.py) checks the measured means and marginals for the examples in Section 8. It uses exact arithmetic over $\mathbb Q(i,\sqrt3,\sqrt{11})$ and includes states of ranks one through six. In the additional pure qutrit check the ordered squared norms are $17550/2401$ and $34602/2401$. Using either one in place of their average would change the formula.
* [controls.py](controls.py) checks singular, positive definite and indefinite inputs and rejects a unit change to an integer numerator in each certificate block. Stock Python and Python with assertions disabled run the same verification steps.

The derivations, including the likelihood identities at zero probabilities, the trace bound, the word estimates and the quantitative arguments for arbitrary qubit biases, are in the paper. Its uses of earlier results are identified in the text.

## SHA-256

```text
378ce60158b7aeab9ab051ff8f95c66a97a41d5cc0bb6aa289608b2e6b7ba9f3  signals.pdf
9bf37aa8f6fa2006a8ab7fddb8d156735bc23304e774deef5d23ae3693b5bf08  signals.tar.gz
```
