# Flat maxima and balanced polynomial factors

[Read the paper](plateau.pdf) · [Download the source and checks](arxiv/plateau.tar.gz)

Split the real roots of a degree-$n$ polynomial among $k$ factors whose degrees differ by at most one. Let $K_k$ be the minimum product of the factor norms divided by the norm of the original polynomial. All norms are uniform on $[-1,1]$, and roots can occur anywhere on the real line. Write $q=\lfloor n/k\rfloor$.

## The result

Suppose the root probability laws converge on the compactified real line to a probability $\mu$ with positive mass at finite locations. Consider the log potential
$$
 B_\mu(x)=\int\log\frac{|x-t|}{1+|t|}\,d\mu(t),
$$
where a root at infinity contributes zero. Suppose its maximizing set on $[-1,1]$ consists of $d\ge1$ disjoint nondegenerate closed intervals strictly inside $(-1,1)$ together with $p$ isolated points.

Theorem 1.1 requires at least one of the following.

- $p\le d+1$.
- The support of $\mu$ has at least $2p-2$ distinct finite points off the maximizing set.
- $p=d+2$ and at least one isolated maximizing point separates every two consecutive maximizing intervals.

At each maximizing endpoint, the fraction of roots in some fixed neighborhood must be at most $q^{-1+o(1)}$. Under these hypotheses the upper power of $n$ in $K_k$ at fixed $k$ is $(k-1)/4+o(1)$. When $k$ and $q$ both grow, the upper bound on $\log K_k$ per factor is $(1/4+o(1))\log q$. Section 4 proves the corresponding fractional estimate when the width grows first. No matching lower estimate in this class is claimed.

The proof uses the initial allocation from [Many balanced factors of polynomials with real roots](https://github.com/nazeeh111/open-physics/blob/6e23544017706444ecb91cfce7d8b51d19e23f2f/problems/parallel-qsp/tradeoffs/manyreal/manyreal.pdf). The new step uses the roots within the maximizing intervals to change the log values at isolated endpoints. Functions of log distances have singularities at those roots. The argument first proves a density statement using averages of logs, then realizes these averages by moving actual roots among the factors.

## An example with two atoms

In Section 5 the log potential takes its maximum at both endpoints and throughout $[-3/5,3/5]$. A continuous root distribution on that central interval is combined with two atoms at about $\pm0.872490413$. Each atom has mass about $0.363004$. The two isolated maxima can be adjusted independently. Table 1 gives the matrix calculation at five different radii.

Table 2 reports the optimal ratios for four finite lists with rounded coordinates. For a degree-15 example with roots inserted at both endpoints, 17,514 ways of assigning multiplicities to three labeled degree-five factors yield a minimum of **7.946662** to six decimal places. Figure 2 shows one allocation attaining that rounded value.

## Reproduce

Run the following with Python 3.12 and its standard library in this directory, or inside `anc/` in the extracted archive.

~~~sh
python3 -BSO software/flatlaw.py
python3 -BSO software/samples.py
~~~

- [flatlaw.py](software/flatlaw.py) brackets the calibration, atom positions and matrix entries, and checks the potential plot against [laws.json](cases/laws.json).
- [samples.py](software/samples.py) certifies rounded quantiles, factor norms, partition counts, optimal ratios and the plotted factor values against [samples.json](cases/samples.json).
- [certify.py](software/certify.py) supplies rational interval operations and logarithm bounds shared by both checks. The mathematical proof of the upper estimates is analytic.

Each checker accepts `--write` to regenerate the data and LaTeX in a working copy. From a checkout, use `python3 -BSO build.py --write` to build the archive and PDF after two clean builds agree. Use `python3 -BSO build.py --match` to compare the PDF bytes on the same TeX installation. From the extracted archive root, run pdfLaTeX on `plateau.tex` three times without shell escape. Both figures are native TikZ.
