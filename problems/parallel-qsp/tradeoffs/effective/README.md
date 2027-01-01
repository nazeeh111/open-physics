# Counting distant real roots in balanced factorization

[Read the paper](effective.pdf) · [Download the LaTeX, examples and programs](arxiv/effective.tar.gz)

Split the zeros of a degree-$n$ polynomial into $k$ groups whose sizes differ by at most one. Multiply the uniform norms of the resulting factors on $[-1,1]$ and divide by the norm of the full product. Write $K_k$ for the smallest ratio over all such assignments. Every zero in this paper is real. Repeated zeros and zeros outside the interval are allowed.

## What counts as one root?

A root at the origin contributes one to the sum below. A thousand roots at distance $1000$ contribute less than one thousandth in total. Define

$$
 M=1+\sum_t (1+|t|)^{-2},
 \qquad L=-\sum_{|t|>4}\frac1t.
$$

The effective count $M$ controls the loss on the real interval even if the net linear term $L$ is very large. In that case all relevant maxima can be confined to a short interval at one end. Section 3 proves this for the full polynomial and every factor of the constructed split.

- **Two factors.** The worst exponent of $M$ is $1/2$. For every $\epsilon>0$ we have $K_2\le C_\epsilon M^{1/2+\epsilon}$. The power cannot be decreased, even when $n/M$ grows arbitrarily quickly.
- **Many factors.** When $k$ and $M/k$ both tend to infinity, the general upper bound on $\log K_k$ per factor is $(1/3+o(1))\log(M/k)$. The examples give a coefficient of $1/4$. The gap is open. Theorem 1.2 includes fixed-width estimates and refinements when zeros stay away from the endpoints.
- **A set above the interval.** For compact sets of height $V\le1$ projecting onto the interval, Theorem 5.1 gives the sharp power $1/2$ at two factors using $M+V|L|$. A single extra nonreal point can cause unbounded loss while $M$ stays bounded and $V$ tends to zero. The general upper coefficient for growing width in this setting is $3/8$.

The proof in Section 2 uses the signed comparison of [Sharp balanced factorization on an interval for polynomials with real zeros](https://github.com/nazeeh111/open-physics/blob/dd9ac5686bf2c7ac6b6587b24c5bfec07a1c3728/problems/parallel-qsp/tradeoffs/realroots/realroots.pdf) and the companion study *Many balanced factors of polynomials with real roots*, Sections 2–11. Section 6 gives a separate, direct proof of the exact optimum for a family with three root locations.

## Solve an example exactly

Use Python 3.12 and its standard library in this directory, or in `anc/` after extracting the source archive.

~~~sh
python3 -BSO software/family.py solve cases/pair.json
python3 -BSO software/family.py verify cases/pair.json cases/pair-answer.json
~~~

[The input](cases/pair.json) specifies two factors of degree $112$ and $Q=28$. The three linear factors are

$$
 V(x)=(1-x)/2,\qquad x,\qquad W(x)=1+(B-1)(1+x)/2 .
$$

For $B=33567/32768$ the polynomial is $V x^{56}W^{167}$. One [optimal split](cases/pair-answer.json) is $V x W^{110}$ and $x^{55} W^{57}$. The exact ratio lies in $[4.0159748280,4.0159748281)$.

The [solver](software/family.py) applies to the family in Theorem 6.1. It accepts integer inputs $k\ge2$, $Q\ge4$, $q\ge4Q$. Put $r=\lfloor k/2\rfloor$, $m=kQ$, $N=kq-m-r$. Supply one of the following options in the JSON file.

- `"B":[p,s]` selects a rational number $B=p/s$ with positive denominator and $1<B\le(m/r)^{r/N}$.
- `"bits":b` selects the largest number in that range with denominator $2^b$ before reduction. The program reports an error if the grid is too coarse.

The row `[count,h,j,l]` in `groups` means that many copies of $V^h x^j W^l$. The maximizing location of a factor containing $V$ is `peak`, represented by $(a+b\sqrt d)/c$. The field `ratio_floor` is the integer part of $10^{10}K_k$. Any output integer needing at least 12,000 bits is encoded as a lowercase hexadecimal string with the prefix `0x` and a leading minus sign for a negative value. Decimal input tokens remain subject to Python’s integer conversion limit. For larger numerators or denominators in `B`, use positive hexadecimal strings in this format, without leading zeros. The field `comparisons` records the index and the sign of the difference between consecutive objective values. The search uses logarithmically many comparisons in $Q$. Their arithmetic cost grows with the input powers.

Other stored examples have [degree 2048](cases/long.json), [seven factors](cases/seven.json) and [eight factors](cases/eight.json).

## Reproduce the checks

~~~sh
python3 -BSO software/check.py
python3 -BSO software/table.py
python3 -BSO software/compact.py
~~~

The [finite checks](software/check.py) include exact radical comparisons, independent norm enclosures, enumeration of 10,067 labeled allocations, prescribed count cuts, degree trees and large-slope examples stored by multiplicity. The [table program](software/table.py) checks all four minima by scanning the one-variable objective with dyadic norm enclosures. The [extra-point program](software/compact.py) verifies four cases of Section 5. Both latter programs regenerate their LaTeX data with `--write`. The proofs of the general bounds are analytic.

To compile the extracted archive, run `pdflatex -no-shell-escape effective.tex` three times at its root. In the project tree, `python3 -BSO build.py` checks the archive, recompiles it in isolation and reports hashes. The option `--match` also requires the same PDF bytes, which depend on the TeX installation and fonts. The option `--write` creates the PDF and the source archive after the full and LaTeX-only builds agree.

This research draft was prepared with AI assistance. The checks documented here are internal. External peer review remains separate.
