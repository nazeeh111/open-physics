# A weighted potential game for many balanced polynomial factors

The [paper](game.pdf) studies the minimum product of the norms of
degree-$q$ factors after normalizing a degree-$kq$ polynomial on
$[-1,1]$. Its main formula concerns a restricted family. One root
can have very large multiplicity. The other roots occupy two
neighborhoods of size $O(1/q)$ at the ends, with the counts in
Theorem 1.1. Their scaled locations can be real or complex.

For this family write $B$ for the worst loss, $h=\lfloor k^2/4\rfloor/k$,
and use natural logarithms. As $k,q$ grow,

$$
\log B=h\log q+\frac{k}{4}\log D+O(\log(2k)+k\log(q)/q).
$$

The real and complex versions each have their own variational
constant $D$, with **$66.43<D<68$** in both cases. We do not
know whether the two constants agree. The upper interval concerns
this family only. Real instances give an unrestricted lower bound
with base $66.43$, improving the previous base $64$ in the
[uniform lower bound](https://github.com/nazeeh111/open-physics/blob/4dffc80e3e1a662aa23eb9654b9461c4d0820fcf/problems/parallel-qsp/tradeoffs/rates/rates.pdf).
This leaves the unrestricted exponent open. There is no general
quantum sample or query lower bound here.

## Check the numbers

Run these commands in `software` using Python 3.12 and the standard
library. In the [source bundle](arxiv/game.tar.gz), use `anc/software`.

~~~sh
python3 -BSO verify_lower.py
python3 -BSO check_dual.py
python3 -BSO finite.py
~~~

The first checker verifies the logarithm of the lower base by
integer intervals, including derivative bounds for all quadrature
errors. The second verifies every interval of `cover-68.json`
and `tail-66.json`. These contain candidate inequalities.
The verifier proves the inequalities throughout the continuous
parameter ranges using exact Bernstein subdivision, together with
the analytic extension in the paper. The proof uses the supplied
integer coefficients, independently of their numerical search.
Expect 3,638 and 439 terminal intervals respectively.

The last checker is slower. It verifies the six rows of the
fixed-width table using the rational positions in `quantiles.json`.
The numbers are millionths of the base in the fixed-width,
large-degree limit. All integer comparisons use explicit guards
that remain active with Python optimizations enabled.
These finite-list computations do not assert an optimum over
the input lists.

The code checks the numerical claims that enter the proof. The
analytic derivations are given in the article. No Lean verification
is claimed here.

## Regenerate the illustrative inputs

The optional command

~~~sh
python3 -BSO quantile.py 15 32 64 128 256 512 > quantiles-new.json
~~~

produces new candidate lists with floating-point midpoint sums.
The file records each root as a pair of integers, its scaled
coordinate in units of $10^{-10}$ and its multiplicity.
Floating-point suggestions may vary with the system. The integer
file shipped with the paper fixes exactly which inputs were checked.

From an ordinary checkout, `python3 -BSO figures.py` in
`software` regenerates `arcs.tex` and `cumulative.tex` in the
parent directory. The diagrams illustrate the formulas. They are
independent of the numerical certificates.

## Compile the paper

In this directory run `python3 -BSO build.py` with pdfLaTeX
available. This checks [the source archive](arxiv/game.tar.gz)
and compiles from its contents. Add `--match` to require the
same PDF bytes on the same TeX installation. To regenerate the
archive and PDF, use `--write`. The builder checks that the full
source bundle and the TeX-only build agree before writing either
artifact. From the unpacked archive, run pdfLaTeX three times
on `game.tex` with shell escape disabled.
