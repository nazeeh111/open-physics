# Balanced factors for quantiles and samples of Jacobi weights

[Read the paper](quantiles.pdf) · [Download the source and checks](arxiv/quantiles.tar.gz)

Take the roots of a polynomial of degree $n$ in $[-1,1]$ and split them among $k$ factors. Require the degrees to differ by at most one and write $q=\lfloor n/k\rfloor$. Let $K_k$ be the least possible product of the factor norms divided by the original polynomial's norm, all taken on this interval.

## The bounds

Suppose a probability law $\lambda$ on the interval has density between fixed positive multiples of

$$
 (1+x)^{\alpha_- -1}(1-x)^{\alpha_+ -1},\qquad \alpha_\pm>0 .
$$

This includes the uniform and arcsine laws. The constants below may depend on the exponents and the two density comparison constants.

- For the midpoint quantiles at probabilities $(i-1/2)/n$, the ratio is at most $C^k$ for all $n,k$. In particular, the bound per factor is independent of degree and width.
- For the first $n$ independent samples of the law, almost surely for every sufficiently large $n$ and every width, $K_k^{1/k}\le C(2+(\log q)/k)^C$. This is bounded by a constant already at $k\ge\log q$. Theorem 5.1 gives a probability estimate simultaneous over all $n,k$.
- The corresponding fractional allocation cost $\Phi_q(\lambda)$ is bounded independently of $q$. See Corollary 5.2.

There is also a deterministic criterion for a list whose interval counts $N(J)$ satisfy

$$
 n\lambda(J)/2-D\le N(J)\le2n\lambda(J)+D
$$

for every interval $J$, with $D\ge1$. Theorem 1.2 gives $K_k^{1/k}\le C(2+D/k)^C$. Roots may coincide or equal an endpoint. In particular, replacing up to a constant times $k$ quantile roots by arbitrary locations in the interval still gives a constant bound per factor.

## What the code does

The [allocation program](software/assign.py) implements the simple rule in Sections 2 and 3. It uses integer coordinates strictly inside the interval and a common positive denominator. No density estimates are needed. It rounds cumulative counts, then exchanges roots in dyadic intervals to control the integral of the count error. The routine returns an allocation and its statistics. A separate program verifies the displayed norm ratios.

The simple rule achieves the quantile and almost sure bounds above. Its more general estimate also uses the nearest distances to the endpoints. Theorem 1.2 uses further exchanges in Section 4 that can depend on the law and count bounds. Those exchanges are outside the simple rule.

The optional [search program](software/search.py) implements Section 8 and achieves the deterministic bound without density parameters. It accepts rational lists including endpoint roots. It compares a finite set of exchanges using exact products on a rational grid. Its direct implementation is intended for small examples. The study proves a polynomial bound on the number of operations.

This distinction matters. At degree 16,384 in Section 7 the ratio from the simple rule is at least **7,254.086562**, while putting the roots into symmetric pairs gives a ratio at most **120**. Exchanging just the first two roots of the ordered list between the factors gives a certified upper bound of **12.001241**. The search can therefore be bounded by 56 on this example just by considering that candidate, without running the full search on a list this large. All the roots are strictly inside the interval.

## Verify and try the rule

Use Python 3.12 and the standard library in this directory, or in `anc/` after extracting the archive.

~~~sh
python3 -BSO software/checks.py
python3 -BSO software/examples.py
python3 -BSO software/obstruction.py
python3 -BSO software/search.py
~~~

For a direct example, run this in `software/`.

~~~python
from assign import partition

numerators = list(range(-63, 64, 2))
factors, stats = partition(numerators, 64, 2)
print([len(row) for row in factors], stats["swaps"])
~~~

Here the roots are the input numerators divided by 64. Both returned lists have length 32. Two exchanges take the ratio of separate norms from **16.737049** to **1.210205**, to six decimal places.

- [checks.py](software/checks.py) reconstructs the integrated errors, tests boundary ties, checks all widths through degree 49 and verifies the near-sharp count example.
- [examples.py](software/examples.py) checks [the recorded cuts](cases/cuts.json) and the printed table and plot against integer product bounds. It tests whether endpoint norms suffice on these specific lists. Its `--write` option regenerates the records and TeX in a working copy.
- [obstruction.py](software/obstruction.py) checks a lower bound before one further exchange and an upper bound afterwards on the lists from Section 7.

From a checkout use `python3 -BSO build.py --write` to build the archive and PDF after two clean builds agree. Use `python3 -BSO build.py --match` to compare PDF bytes on the same TeX installation. From the extracted archive root run pdfLaTeX on `quantiles.tex` three times without shell escape. Both figures are native TikZ.
