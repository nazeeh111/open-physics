# Exact checks for *Sharp information exclusion for two qutrit bases*

[Paper](../../paper/exclusion.pdf) · [LaTeX](../../paper/exclusion.tex) · [Source archive](../../paper/arxiv/exclusion.tar.gz) · [Input hashes](inputs.sha256) · [Lean coverage](../../lean/README.md)

Run in `problems/cqc-2x3/` with Python 3.10 or later. The calculations use only the standard library. No optimizer or floating-point tolerance enters the verification.

```sh
python3 -I -B checks/exclusion/verify.py --replay
python3 -I -B checks/exclusion/controls.py
python3 -I -B checks/exclusion/verify.py --build
```

The first command checks the exact member list and SHA-256 digests, compares each archived file with its repository copy, and runs both checkers on files extracted to a fresh directory. The second command tests indefinite and singular matrices and alters one numerator in a temporary copy of each certificate. The third command runs pdfLaTeX three times on the extracted article. Combine `--replay` and `--compare` to include a byte comparison against the published PDF on the same TeX installation. A different TeX version can produce different bytes.

For the archive alone, extract it and run `python3 tradeoff.py` and `python3 jordan.py` in `anc/`. Run `pdflatex -no-shell-escape -halt-on-error exclusion.tex` three times at the archive root. References are in the source.

## What is checked

| Input | Orders | Ranks | Identity |
| --- | --- | --- | --- |
| [profile-grams.json](profile-grams.json) | 8 × 20 | 10, 11, 11, 12, 9, 10, 10, 11 | The two covariance estimates for weighted information exclusion |
| [moments.json](moments.json) | 3 × 45 | 35, 36, 37 | The second-moment inequality with factor $1/9$ |
| [jordan.json](jordan.json) | 3 × 75 | 52, 53, 54 | The centered inequality with $(\beta,\kappa)=(1,7/5)$ |
| [reinforced.json](reinforced.json) | 3 × 75 | 52, 53, 54 | The centered inequality with $(\beta,\kappa)=(4/3,4)$ |

Each order is the size of one symmetric Gram matrix. [tradeoff.py](tradeoff.py) and [jordan.py](jordan.py) use integer Schur complements. A zero pivot is accepted only with a zero row in the remaining matrix. Both scripts expand the certificates and compare every coefficient. For the centered identities they use the two zero-mean equations as described in the article. An independent check of the last three rows used direct qutrit matrices over the Eisenstein integers, the conjugate elimination order and reverse-order sign tests. The analytic reductions and the sharpness examples are in the article. These identities do not decide the unrestricted two-table inequality.

The extracted archive was typeset with TeX Live 2026. All 16 PDF pages were inspected visually. The SHA-256 digests are

```text
c4b0d32fd3db4223bbda7dd54096e0269eba691741087d0defe8dd3f002a182f  paper/arxiv/exclusion.tar.gz
6254effe870a58da4ed80bfa7d4da14b7bfe7b98e88d00c1d1e15b919448dd88  paper/exclusion.pdf
```
