# Distant zeros in balanced polynomial factorization

[Read the paper](compression.pdf) · [Download the LaTeX source, example and checks](arxiv/compression.tar.gz)

Split a complex polynomial $P$ into two factors $A,B$ whose degrees differ by at most one. Write $K_2(P)$ for the **least** value of $\|A\|\|B\|/\|P\|$, with uniform norms on $[-1,1]$. The ratio is one when the factors reach their maxima together.

## How much do faraway zeros matter?

For every occurrence of a zero $z$ count $(1+|z|)^{-2}$, and add one to the total. Call the result $M$. Write $m$ for the number of occurrences with $|z|\le12$. The paper proves two bounds with absolute constants.

$$
   K_2(P)\le C M^{1-c},\qquad K_2(P)\le C(2+m)^C\sqrt M,\quad c>0.
$$

Both estimates are independent of the degree once these counts are fixed. The first uses the [balanced signing construction](https://github.com/nazeeh111/open-physics/blob/6e23544017706444ecb91cfce7d8b51d19e23f2f/problems/parallel-qsp/tradeoffs/saving/saving.pdf) with a smaller polynomial. The second is proved separately by comparing positive and signed logarithmic potentials. Section 1 gives refinements when contributions of distant roots cancel.

For $R\ge13$ and fixed $s\ge1$, the worst cost for degree $n$ with at most $s$ zeros of modulus less than $R$ is comparable to $\sqrt{1+n/R^2}$. The constants may depend on $s$. A single nearby zero already suffices for the lower bound. The [earlier one-exception law](https://github.com/nazeeh111/open-physics/blob/6e23544017706444ecb91cfce7d8b51d19e23f2f/problems/parallel-qsp/tradeoffs/distance/distance.pdf) includes the dependence on how close that zero can be to the endpoints. The [sparse-root result](https://github.com/nazeeh111/open-physics/blob/6e23544017706444ecb91cfce7d8b51d19e23f2f/problems/parallel-qsp/tradeoffs/duality/duality.pdf) permits a shrinking distance cutoff. The present paper gives a bounded prefactor for any fixed number of nearby zeros with the stated radius cutoff. The unrestricted exponent remains open between $1/2$ and $1-c$.

## Reproduce an exact split

Use Python 3.10 or newer with the standard library. Run these commands here, or under **anc/** in the unpacked archive.

~~~sh
python3 -BSO software/witness.py 986 14 --bits 35
python3 -BSO software/witness.py 986 14 --bits 35 --check cases/height14.json
~~~

The example has one root at $-1$ and 985 roots at $a+14i$. The exact $a$ is the unique solution in $(0,1)$ of the calibration equation in Section 2. The certificate places it between $5530708947/2^{35}$ and $5530708948/2^{35}$. The factor containing $-1$ takes 492 copies of the high root. The other takes 493. The cost is exactly $5^{493/985}$, about $2.238$. Figure 1 compares the two factor moduli and the full product across the interval.

The positional arguments are the degree $n$ and integer height $R$. They must satisfy $R\ge13$ and $n-1\ge4(1+R^2)$. The optional positive bit count sets the width of the enclosure. The certificate stores its two integer numerators, with common denominator two to that power. The cost has a positive rational base and a rational exponent. Assignments and degrees remain compressed. For a second example, including odd degree, use

~~~sh
python3 -BSO software/witness.py 987 14 --bits 40
~~~

The checker recomputes the two endpoint comparisons by convergent positive series, validates the complete allocation and verifies the cost formula of Section 2. The formula concerns the implicitly defined exact root. Substituting a rounded root changes the input. Use trusted local input sizes. Large integer conversions may reach Python's decimal digit limit.

## Run all checks

~~~sh
python3 -BSO software/check_witness.py
python3 -BSO software/zoom.py
python3 -BSO software/effective_check.py
python3 -BSO software/drawings.py
~~~

| Program | What it checks |
|---|---|
| [Certificate tests](software/check_witness.py) | Seven successful examples, six independent power brackets and twelve rejected alterations |
| [Compression checks](software/zoom.py) | Signed moments, replacement counts, reference parity, large linear terms and exact lower calibrations |
| [Potential checks](software/effective_check.py) | 102 rational weights with certified distant roots, 306 scale calculations, 1,316 clipping edges, energy signs and radial rounding |
| [Drawing checks](software/drawings.py) | 387 values in Figure 1 and 257 in Figure 2. The optional **--write** regenerates the drawing data |

The general results are mathematical existence proofs. The executable split is for the calibrated family. The other programs test proof ingredients and do not implement the general algorithm. There is no Lean formalization of these two analytic estimates here. In the direct two-thread experiment, a split of cost $K$ causes rescaling by $K^2$ and a factor $K^4$ in a standard sufficient trial count. These are statements about normalization and an upper guarantee. A lower normalization bound alone gives no computational lower bound.

## Build

Run pdfLaTeX on **compression.tex** three times with shell escape disabled. The figures use native TikZ and supplied data. The article builds without running Python. In the checkout, the following commands compare clean builds and then validate the committed source archive and PDF.

~~~sh
python3 -BSO build.py --write
python3 -BSO build.py --match
~~~

The **--write** option replaces the local archive and PDF only after an archive build and a separate TeX-only build agree. For a read-only archive check that allows a different TeX distribution, run the build script without options. The build script and the member list are checkout tools.
