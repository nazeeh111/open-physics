# Sharp powers for balanced polynomial factors from the locations of large values

[Read the paper](peaks.pdf) · [Download the source and checks](arxiv/peaks.tar.gz)

Split the real roots of a degree-$n$ polynomial among $k$ factors whose degrees differ by at most one. Take each uniform norm on $[-1,1]$. Write $K_k$ for the smallest product of the factor norms divided by the norm of the original polynomial. The factors can reach their maxima at different points. The question is how much that can cost.

## A criterion using the root distribution

Let $q=\lfloor n/k\rfloor$ tend to infinity. Suppose the root probability measures converge weakly on the compactified real line to a law $\mu$ giving positive mass to finite points. Consider the locations where the following function is largest on $[-1,1]$, taking the contribution from infinity to be zero.

$$
 B_\mu(x)=\int \log\frac{|x-t|}{1+|t|}\,d\mu(t).
$$

A sufficient condition in Theorem 8.1 is that there are **at most seven maximizing locations** and that, for each maximizing endpoint, the fraction of roots in some fixed neighborhood is at most $q^{-1+o(1)}$. There is no restriction on the number of distinct roots at any degree.

- At fixed width the upper power of $n$ is $h_k=\lfloor k^2/4\rfloor/k$, up to $o(1)$ in the power.
- If $k$ and $q$ both grow at any relative rate, the upper bound on $\log K_k$ is $(1/4+o(1))k\log q$.
- Corollary 8.3 gives the same coefficient in the fractional problem obtained by letting the width grow first. A feasible law there is a distribution over groups of $q$ roots that reproduces the prescribed root frequencies in expectation.

The two-root example in Section 8.4 attains the leading powers in this class. It gives the exact cost for every degree residue modulo the width. For instance, at width five, the sharp upper power on this class is $6/5$. With full rank, or in either of the last two cases of Theorem 8.1, the fixed-width upper power is $(k-1)/4$. Sharpness of that smaller upper bound is a separate question.

## High projections and endpoint scales

Theorem 5.1 also treats cases in which the count condition near a maximizing endpoint fails. Raise the height above a point $x$ of the interval until the modulus of the full polynomial reaches $\mathrm e$ times its real maximum, capping this height at one. Write $H_x$ for the capped height. The high projections are the points where

$$
 \sum_{t}\frac{H_x^2}{H_x^2+(x-t)^2}\le(\log n)^3 .
$$

The sum counts each occurrence of a root. These projections include the eventual maximizing points of every constructed factor. At unit scale and at gaps in the limiting endpoint depths, the theorem uses a rank condition on log distances between limiting projections and available groups of roots. Proposition 7.1 proves the condition automatically through seven finite positions at each required scale. Section 6 gives sufficient conditions for infinite sets. Section 9.1 exhibits an endpoint with distinct depths $1/2$ and $3/4$.

The argument uses the companion paper [Many balanced factors of polynomials with real roots](https://github.com/nazeeh111/open-physics/blob/6e23544017706444ecb91cfce7d8b51d19e23f2f/problems/parallel-qsp/tradeoffs/manyreal/manyreal.pdf) for the initial allocation. The sharp power with arbitrary real roots and more than two factors remains open.

## Reproduce the finite calculations

Use Python 3.12 and its standard library from this directory, or from the folder `anc` inside the extracted source archive.

~~~sh
python3 -BSO software/allocations.py
python3 -BSO software/columns.py
python3 -BSO software/gaps.py
~~~

- [allocations.py](software/allocations.py) checks the finite comparison, the ordered cuts and 1,375 degree and width pairs in the exact lower example.
- [columns.py](software/columns.py) isolates the poles in two examples with seven maxima. It checks the signed matrix entries and two determinants in each case against [columns.json](cases/columns.json).
- [gaps.py](software/gaps.py) reproduces the two-height table and the calibrated three-peak potential against [examples.json](cases/examples.json).
- [certify.py](software/certify.py) supplies rational enclosures for logarithms and verifies rounded entries. The mathematical proofs of the asymptotic estimates are analytic.

The two programs producing tables accept a `--write` option to regenerate the corresponding records and TeX in a working copy. From a checkout, use `python3 -BSO build.py --write` to create the archive and PDF after two clean builds agree. Use `python3 -BSO build.py --match` to compare the stored PDF byte for byte on the same TeX installation. To typeset from the extracted archive, run pdfLaTeX on `peaks.tex` three times without shell escape. All figures are native TikZ.
