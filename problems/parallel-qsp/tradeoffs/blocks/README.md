# Optimal block sizes for estimating a spectral window by joint quantum measurements

When a measurement can use a block of copies, its best unbiased score depends on how many copies the block contains. For the beta window of degree $N=k(2q+1)$, the block length minimizing $nB_n^2$ approaches $2N$ as both the width $k$ and the degree cap $q$ grow. Here $B_n$ is the smallest possible uniform bound on the absolute value of one unbiased score on $n$ copies.

**For $k=4$ and $q=16$ the degree is 132. The unique optimum for the range criterion is 260 copies per block.** The variance calculation gives an additional option using larger blocks. Both guarantees below apply at absolute error $1/100$ with failure probability at most $1/20$ for every finite-dimensional input state.

| Guarantee | Copies per measurement | Independent measurements | Sufficient copies |
| --- | ---: | ---: | ---: |
| Bounded range and arithmetic mean | 260 | 112,098 | 29,145,480 |
| Variance and monotone estimating equation | 1,200 | 2,829 | 3,394,800 |

These counts assume ideal joint measurements on independent copies. They charge no gate complexity or hardware overhead. The second estimate uses a different aggregation rule that can introduce bias. Optimizing the range certificate does not establish the least number of copies for general estimation.

## Run the main checks

Use Python 3.10 or newer and the standard library. The release was tested with Python 3.12. Run commands from this directory, or from `anc/` in the extracted source archive. The scripts use explicit checks that remain active under optimized Python.

~~~sh
python3 -BSO software/range_bound.py 4 16 260
python3 -BSO software/block_check.py
python3 -BSO software/variance_check.py
python3 -BSO software/variance_test.py
python3 -BSO software/estimate.py
~~~

- `range_bound.py K Q N` computes the largest scalar Bernstein coefficient $A_n$ of the filter and the optimal uniform score bound $B_n$. The third argument is the actual block length. It requires even $k\ge2$, integer $q\ge9$ and $n\ge k(2q+1)$. For $3n\le qk(2q-1)$ it gives the exact maximum and a two-row witness. For larger blocks it gives rigorous lower and upper bounds. The API `comparison(k, q, n, max_terms=100000)` returns exact fractions. Its budget limits the number of nonzero scalar coefficients.
- `block_check.py` independently proves the unique range optimum at 260 copies. It checks signed prefix sums, a witness at the partition (252, 8), the competing lengths through 509, and the analytic exclusion of all lengths from 510 onward. It also checks the rounded budget with rational bounds on the logarithm.
- `variance_check.py` regenerates every finite inequality from the variance proof. It computes the complete binary polynomial with 1,201 coefficients, checks all transformed derivative signs and verifies the location and height of its maximum. The reduction from general spectra to a binary extremizer uses the conditional averaging argument of the manuscript.
- `variance_test.py` computes all 601 two-row scores independently with the Frobenius formula and differentiates their exact Schur probabilities at both endpoints. The maximum of $1200\,\mathrm{Var}$ is between 45.917401591998 and 45.917401591999. Up to order and zeros the unique maximizing spectrum is binary, with smaller entry between 0.0175297867247391287 and 0.0175297867247391288. The proof for larger blocks bounds the excess of $n\,\mathrm{Var}$ above the maximal derivative variance by $817/(n-1)$. It does not assert the same maximizing spectrum for other block sizes.
- `estimate.py` certifies the second row of the table and tests the implementation on artificial outcomes. For a supplied sequence of exactly 2,829 measured partitions of 1,200, call `estimate(rows)` in that module. It uses rational comparisons and at most 21 bisections to account for the final numerical tolerance. Two fixed examples with 7 and 31 distinct labels exercise the full bisection. For speed the program keeps upper and lower integer bounds for each positive product. It rescales both endpoints by a common power of two, rounding outward after every multiplication. Disjoint intervals certify the sign. If the intervals overlap, a full integer comparison resolves the sign, including an exact tie.

For example, the first command encloses $A_{260}$ in [1.23247137895529, 1.23247137895530] and $B_{260}$ in [1.23263715807726, 1.23263715807727]. The [complete range table](cases/range.csv) records exact rational maxima, a maximizing second row and the charge rounded to ten decimal places for every block size from 132 through 661.

## Process one partition

A weak Schur measurement returns a list of positive row lengths in decreasing order, with ties allowed. The rows sum to the number of copies. **Only that list and the window parameters are needed to produce a score.** The spectrum is used separately to calculate an exact probability law for a controlled example.

~~~sh
python3 -BSO software/collective.py score --beta 4 16 --n 260 --shape 252 8 --exact
python3 -BSO software/collective.py moments --beta 4 16 --n 260 --spectrum .97 .03
python3 -BSO software/collective.py moments --window 3 1 2 --scale 3/2 --n 10 --spectrum 1/2 1/3 1/6
~~~

- `--beta K Q` uses the summand $F(x)=p^{-k}x^{k(2q-1)}(1-x^2)^k$, where $p=(1-1/q)^{q-1}/q$. The scoring program supports $k\ge1$ and $q\ge2$ even when the range theorem does not apply.
- `--window A S1 S2 ... --scale C` supplies a general summand $C x^A\prod_i(1-x^{S_i})$. All exponents are positive integers, the list of gaps is nonempty, and its sum must be at most $A$. The scale is positive and defaults to one.
- `--n N` gives the block length, at least the degree. Supply exactly one filter specification. Avoid trailing zero rows in `--shape`. For `--spectrum`, list all eigenvalues including multiplicities, summing exactly to one. Zero eigenvalues are allowed.
- `moments` reports the mean, raw second moment, variance, derivative variance, largest absolute score on the supplied support and one corresponding shape. This support may omit the global maximizer. The program checks the trace by independent polynomial evaluation, normalizes total probability exactly and verifies the variance inequality. The command stops before enumeration if more than `--max-shapes` supported shapes are needed (default 100,000). It never truncates the law.
- Use unsigned ASCII integers, fractions like `97/100`, or ordinary decimals like `.97`. Supply integer arguments as whole numbers. Spaces separate tokens. Repeated options, abbreviations, scientific notation and binary floats in the API are rejected.
- `bounds` has closed decimal endpoints computed by floor and ceiling division. The number of decimal places is configurable with `--digits` (default 14, allowed 1 to 1000). The `--exact` option adds `ratio_hex` pairs for reduced numerator and positive denominator. Decode with `Fraction(*(int(x, 16) for x in pair))`. Hexadecimal protects these exact fraction fields from a decimal conversion limit. Input tokens, other decimal fields and the endpoints still need to fit the interpreter's decimal limit. A limit violation can produce a clean error even with `--exact`.

The following API example runs from `software/`.

~~~python
from fractions import Fraction as Q
from collective import Block, Window, beta

block = Block(beta(4, 16), 260)
score = block.score((252, 8))
law = block.moments([Q(97, 100), Q(3, 100)])
small = Block(Window(3, (1, 2), Q(3, 2)), 10)
print(small.moments([Q(1, 2), Q(1, 3), Q(1, 6)]).mean)  # 1693/15552
~~~

## Finite checks and figure data

~~~sh
python3 -BSO software/range_test.py
python3 -BSO software/mixture_test.py
python3 -BSO software/test_collective.py
python3 -BSO software/benchmark.py
python3 -BSO software/study.py
~~~

The range test compares an integer recurrence for the scalar coefficients against alternating binomial sums. It includes the equality case $q=9$, $k=34$, $n=646$ and lengths on both sides of the short-list cutoff. The mixture test compares characters computed by a separate rim-hook rule with the convex combinations obtained by enumerating skew tableaux. It checks the need for the cycle length restriction. The postprocessing tests include every single-cycle character through nine copies, weighted word enumeration by row insertion, direct permutation matrices on small alphabets, two-row subset characters, sign conventions, repeated eigenvalues, pure spectra and invalid inputs.

The [control archive](cases/controls.json) records 17 exact finite laws. It includes the degree-132 filter on binary, three-entry and pure spectra, repeated eigenvalues and smaller mixed filters. Each case gives its argument list, shape count, an absolute maximizer, outward decimal enclosures and a checksum. `benchmark.py` regenerates and compares the entire archive. The checksum covers the six named fields under `bounds` in sorted order. Write one ASCII line per exact fraction as `name=numerator/denominator` using lowercase hexadecimal without a prefix and a final newline. The checksum identifies the computation. The arithmetic checks supply the evidence.

At spectrum (0.97, 0.03) the score variance at 260 copies lies in [0.13458836245981, 0.13458836245982]. At spectrum (0.97, 0.02, 0.01) it lies in [0.13455477266540, 0.13455477266541]. The exact-law calculation is practical at small rank. It enumerates every supported partition, so high rank or very large numbers can be expensive. Use trusted, reasonably sized inputs.

`study.py` verifies the range table, [binary variance table](cases/variance.csv) and the three generated TikZ curve files against independent recomputation. The 401 variance plot samples are rational evaluations rounded to twelve decimal places. The gridded figures illustrate theorems proved independently of the plots. Use `--write` only to regenerate those tables and coordinates in a source checkout.

## Scope and sources

The paper uses the standard weak Schur law and normalized character estimator of O'Donnell and Wright, [Quantum spectrum testing](https://arxiv.org/abs/1501.05028). The row product comes from the single-cycle specialization of Lassalle's [normalized Murnaghan rule](https://arxiv.org/pdf/0707.2732#page=6). The orthogonal decomposition is part of the theory of [quantum U-statistics](https://arxiv.org/abs/1004.2452v2). The paper proves its particular sharp range comparison, conditional two-row reduction and finite variance certificate. The exact tests complement the mathematical argument. There is no end-to-end formal verification, circuit simulation or claim about gate complexity.

## Build the article

In the project checkout run `python3 -BSO build.py --write` to assemble the source archive and compare two clean PDF builds. To check an existing archive against its sources and PDF use `python3 -BSO build.py --match` with the same TeX distribution and fonts. In an extracted source archive compile `blocks.tex` with pdfLaTeX three times. The bibliography and all figure coordinates are included in the TeX files. No numerical code is required to typeset the article.
