# Checks for *Mixed moments for qubit–qutrit complementary correlations*

[Paper](../../paper/moments.pdf) · [LaTeX](../../paper/moments.tex) · [Bundled source](../../paper/arxiv/moments.tar.gz) · [Input hashes](inputs.sha256) · [Lean 4](../../lean/Moments.md) · [Contributions](../../README.md#contributions-and-review)

Theorem 1.1 applies to every rank when the two binary probabilities of $+1$ both lie in $[2/5,3/5]$. The claimed gap is $L/(4000\ln 2)$ bits or more, where $L$ is defined in Section 1. The general sign remains open.

## Reproduction

From the [problem directory](../../README.md), use Python 3.10 or later with the standard library.

~~~sh
python3 -I -B checks/moments/verify.py
python3 -I -B checks/moments/verify.py --replay
python3 -I -B checks/moments/verify.py --build
~~~

The first command checks the manifest, archive member names, sizes and every input byte. The second runs all five programs below in a fresh extraction. The third compiles the archived source three times with pdfLaTeX and shell escape disabled. Use `--compare` in place of `--build` to require identical PDF bytes with the same TeX installation. Use `--pack` with an unused file path to rebuild and verify the archive. The release build used TeX Live 2026. All 13 pages were rendered and visually inspected.

## What the programs check

- [scalars.py](scalars.py) checks the derivative and curvature bounds, all 64 intervals in Lemma 3.1, the bounds in Lemma 3.2 and the constants in Proposition 4.1.
- [forms.py](forms.py) expands the trace words using the Weyl multiplication law. For each of ten unordered pairs of vertices it checks 5,115 coefficient positions modulo the centering equations. It checks all 40 matrices by integer elimination with exact division and explicit zero-row tests.
- [operator_verify.py](operator_verify.py) uses explicit three by three matrices over the Eisenstein integers and different centering pivots. It tests all 16 ordered pairs. For each block it constructs an invertible integer change of basis and checks the resulting matrix by direct multiplication. Every block has 11 zero rows and a positive strictly diagonally dominant principal block of size 64.
- [operator_controls.py](operator_controls.py) checks that the independent program rejects an incorrect exchange of the settings, a one-unit numerator change, an increase in the claimed constant and three invalid matrices. It also checks a singular positive matrix.
- [example.py](example.py) checks the bases, tables, Hermiticity, trace, characteristic polynomials, zero multiplicities and entropy intervals of Section 6. It uses rational pairs and integer arithmetic, with sign changes in disjoint intervals for nonzero roots. Zero has entropy contribution zero. The negative control uses a **four-dimensional** second party.

[forms.json](forms.json) contains the ten sets of four rational matrices in the ordering specified in Section 5. No floating point optimization or external solver enters either check of the proof.

## Entropy intervals in bits

| Second dimension | Rank | Strict interval for $10^{10}G_2$ |
| --- | ---: | ---: |
| 3 | 3 | $(3204131616,3204131617)$ |
| 3 | 6 | $(1494580705,1494580706)$ |
| 4 | 4 | $(-4041607,-4041606)$ |

The first two examples illustrate the bound at the corner and after adding white noise. The last demonstrates where a dimension-independent extension would fail.
