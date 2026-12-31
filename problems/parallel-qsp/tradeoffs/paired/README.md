# A joint endpoint bound for balanced polynomial factors

[Paper](paired.pdf) · [LaTeX, certified data and checks](arxiv/paired.tar.gz)

How small can the product of separate maxima be when we can choose which roots belong to each factor? For a complex polynomial of degree $n$, write $K_k$ for the minimum of $\prod_j\|P_j\|/\|P\|$ over $k$ factors with degrees differing by at most one. All norms are on $[-1,1]$.

Theorem 1.1 bounds the log loss per factor, $(\log K_k)/k$, when $k=n^{o(1)}$. The notation $n^{o(1)}$ permits growth slower than every fixed positive power of $n$. The table gives upper coefficients of $\log n$ up to terms tending to zero. A clear endpoint is at distance at least $n^{-o(1)}$ from every root.

| Root condition | No endpoint clearance required | One endpoint clear | Both clear |
|---|---:|---:|---:|
| At most $n^{o(1)}$ occurrences near the interval | $1/3$ | $1/3$ | $1/4$ |
| Additional nearby sites of arbitrary multiplicity under the local count in Theorem 1.1 | $3/8$ | $1/3$ | $1/4$ |

Near means distance less than $R$, with $1/R=n^{o(1)}$. The number of distant sites is unrestricted. The first line uses a common constraint on the endpoint probabilities across the factors. Treating the two endpoints independently would give only $3/8$ in the first column. The finite-width formulas in the paper keep the dependence on $k$ and the actual endpoint distances.

The fractional result takes the width to infinity first at local degree $q$. In particular, if the probability of a nearby root is at most $q^{-1+o(1)}$ and $1/R=q^{o(1)}$, the limiting log loss per factor has upper coefficient $1/3$ in $\log q$. One example gives $1/4$. These are bounds on a restricted class. The sharp unrestricted exponent is open.

## Why the finite examples matter

For the interior example the expected number of zero roots in a tuple is one half. At even degrees through 770 the optimal law uses zero and two copies with probabilities $3/4$ and $1/4$. From degree 772 it uses zero and one with equal probability. The two formulas give different leading coefficients. At odd degrees the maximizing point for a tuple without the zero root moves from the endpoint to an interior critical point between degrees 25 and 27.

The companion study *Sharp two-factor powers for polynomials with sparse roots near an interval* supplies the starting allocation, Green comparison and rounding lemmas. The article identifies the specific inputs and gives the added estimates.

## Reproduce

Use Python 3.12 and its standard library in this directory, or in `anc/` after extracting the source archive.

~~~sh
python3 -BSO software/laws.py
python3 -BSO software/invariants.py
python3 -BSO software/games.py
python3 -BSO software/activation.py
~~~

The [law checker](software/laws.py) verifies [rational brackets](cases/laws.json), the two transitions and every printed table entry. Use its `--write` option only in a working checkout to regenerate the brackets and table. The [count checks](software/invariants.py), [finite common-mean games](software/games.py) and [dyadic activation tests](software/activation.py) check finite steps separately. They do not constitute a formal verification of the asymptotic estimates.

In a checkout, `python3 -BSO build.py --write` rebuilds the archive and PDF after two clean compilations agree. Use `python3 -BSO build.py --match` to check the stored PDF on the same TeX installation. From the archive root run pdfLaTeX three times on `paired.tex` without shell escape. No external figure files or bibliography processor are required.
