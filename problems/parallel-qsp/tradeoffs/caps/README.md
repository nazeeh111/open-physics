# Polynomial factorization under a degree cap at four root locations

Read [the manuscript](caps.pdf). The entry point for typesetting is [caps.tex](caps.tex). The PDF contains four vector figures, two tables and internal links. All numerical values in the final section are checks on particular inputs.

## Result

For a monic degree-`n` polynomial on the interval `[-1,1]`, a slot holds at most `q` roots. The objective is the product of the slot norms divided by the full norm. The theorem concerns the logarithm of the smallest ratio, maximized over inputs with at most four distinct complex roots.

Write `a = n/q` and `k = ceil(a)`. The error about `F(a) log(q)` is bounded by an absolute constant times `k`, even when the number of available slots grows. At `a >= 2` the worst positive remainder has order `k`. With only three sites the exponent is `h(a) = max_r r(1-r/a)` for integer `r`. The four-site exponent differs exactly on `1 < a < 4/3`. Theorems 3.1 and 5.1 give the precise statements. The paper proves an estimate for a norm ratio and makes no general query or measurement lower-bound claim.

## Typeset the article

Run the following in this directory with pdfLaTeX from a recent TeX Live installation and Python 3.12.

```sh
python3 -BSO build.py --match
```

In a checkout this verifies the source archive and requires a byte-identical PDF. To rebuild both files with a local TeX installation, use `--write`. In the extracted archive use the direct build below from the top level. The manuscript uses AMS classes, Latin Modern, mathtools, booktabs, geometry, microtype, TikZ and hyperref. The code needs no external images, font downloads, network access or bibliography engine. For a direct TeX build run this command three times.

```sh
pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode caps.tex
```

All 23 TeX files belong together. The introduction and finite checks are separate inputs around `caps-body.tex`. The driver defines the shared macros and drawing styles and includes `curves.tex` in the preamble. The references to the companion paper identify parallel geometry arguments, which are derived here in the degree-cap setting.

## Reproduce the finite checks

These scripts use the Python standard library. Run with assertions enabled from this directory in the checkout or from the `anc/` directory in the extracted archive.

```sh
python3 -BS software/plotdata.py
python3 -BS software/checks.py
python3 -BS software/examples.py
```

- `plotdata.py` reconstructs the points in Figures 1 and 3 from the branch formulas and reference profiles. It compares the result to the embedded values in `curves.tex`. The optional `--write` flag regenerates that file. Figures 2 and 4 use explicit coordinates in TikZ.
- `checks.py` uses rational arithmetic for the packet construction, common-share rounding, signed and nested pairs, progressions, the short relation, price intervals and aggregate changes. It includes the example where one grid step is insufficient and cases where rounding a transfer at a fixed share leaves a nonzero error.
- `examples.py` evaluates the real and nonreal lower constructions, including the rounded allocations and the test-function cancellation. The reported logarithms use high-precision decimal arithmetic. The lower and feasible-assignment offsets in Table 2 come from the five fixed fractions at degree `60 * 10**60`. The program also tests a smaller fraction with a larger maximizing index.

These checks cover finite identities and sample inputs. The uniform asymptotic bounds rely on the analytic proofs. The decimal calculations do not certify outward-rounded intervals or optimize over all allocations.
