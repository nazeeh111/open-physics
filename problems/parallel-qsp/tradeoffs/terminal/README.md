# Endpoint conditions for the one-third bound in balanced polynomial factorization

[Paper](terminal.pdf) · [Source archive](arxiv/terminal.tar.gz)

For a complex polynomial of degree $n$, split the indexed roots into $k$ factors of degrees $q$ and $q+1$, with $q=\lfloor n/k\rfloor$. On $[0,1]$ let $K_k$ be the least product of the factor norms divided by the norm of the polynomial. Multiplicities count, and conjugate roots may be assigned separately. An affine change of interval preserves this problem.

The [known general bounds](https://github.com/nazeeh111/open-physics/blob/652453e41c8185db5d124d30a5ad2fca00b7b221/problems/parallel-qsp/tradeoffs/frontier/frontier.pdf) leave a gap between $1/4$ and $1/3$ in the worst coefficient of $\log K_k/(k\log q)$ as both $k$ and $q$ grow. This paper asks what would be necessary to approach the upper coefficient.

## The conditions at one end

If the coefficient tends to $1/3$, some subsequence has a single endpoint $e$ satisfying all the following conditions. They apply on every fixed band of depths $0<a\le s\le b<1$. The depth of a root at distance $d$ is $-\log d/\log q$.

* Only $o(k)$ roots have $q^{-b}\le |t-e|\le q^{-a}$.
* The number of roots with $|t-e|\le q^{-s}$, divided by $k$, is $q^{o(1)}$ and has fractional part tending to $2/3$.
* The projected slope $p_e(s)=k^{-1}\sum_{|t-e|>q^{-s}}\operatorname{Re}((1-2e)/(t-e))$ is positive and equals $q^{1+o(1)}$. The actual inward log derivative of this outer product is $-k p_e(s)$.
* Some large values in the common smoothed comparison approach $e$ more slowly than every fixed negative power of $q$. All fixed intermediate bands are eventually free of those large values.

For example, if each endpoint has at least $ck$ roots in a fixed intermediate band for some constant $c>0$, then a strict improvement below $1/3$ follows. The bands can differ. The proof supplies no explicit numerical gap. Attainability of the upper coefficient is open.

Theorem 1.1 states the root-only conditions. Sections 2–5 exclude a macroscopic interior distribution in the comparison. Section 6 allows several maximizers to approach one endpoint. Section 7 proves the count obstruction, using both exchanges of many copies and a direct swap on a prescribed integral chain. Sections 8–9 combine the conclusions and show that replacing $o(k)$ roots cannot affect the limiting coefficient. Figures 1–2 illustrate the logarithmic depths and a simple exterior component of the potential difference.

## Input statistics with rational arithmetic

[diagnostics.py](software/diagnostics.py) accepts a list of triples `(real_part, imaginary_part, multiplicity)`. Use integers, `Fraction` objects or rational strings for all coordinates and depths. The routine counts both boundaries of the band, assigns a point exactly at the cutoff to the inner disk and computes the slope on the remaining occurrences. Its last output per end is the sum of inverse squared distances over the same outer list divided by $k$.

~~~python
from software.diagnostics import endpoint_data

roots = [(0, 0, 2), ("1/8", 0, 1), (0, "1/4", 4),
         ("1/2", 0, 1), (1, 0, 4), (3, 0, 36)]
q, left, right = endpoint_data(roots, 3, "1/4", "1/2", "3/4")
print(q, left.band, left.disk, left.residue, left.slope)  # 16 6 7 1/3 6
print(right.band, right.disk, right.slope)                 # 1 4 -1082/357
~~~

A single list does not determine any of the limiting hypotheses.

## Reproduction

Use Python 3.12 and the standard library. In this folder or in the archive's `anc/` directory, run the seven checks.

~~~sh
for name in diagnostics interior donors strips residue disks stability
do
    python3 -BSO "software/$name.py" || exit 1
done
~~~

| Program | Finite comparison |
| --- | --- |
| `diagnostics.py` | Compressed and expanded root lists, reflection, exact boundary ties |
| `interior.py` | The paired maxima and moving quartic, profile envelopes, signed and absolute fourth moments |
| `donors.py` | Two-donor exchange inequalities and 127,686 fractional matrices with integer margins |
| `strips.py` | The cyclic count assignment on integral links and the one-donor margin |
| `residue.py` | The perpendicular bisector and the transfer of rounded counts to degree groups |
| `disks.py` | The disk contraction, 876,951 count transfers and 61,921 exchange comparisons |
| `stability.py` | A separate dynamic program for donor feasibility, the polynomial family from Section 9, block deletion and exact optimal costs after replacements |

The programs test finite identities and examples. The proofs of compactness, comparison and passage to limits are in the paper and its references. The [pinned companion sources](https://github.com/nazeeh111/open-physics/tree/652453e41c8185db5d124d30a5ad2fca00b7b221/problems/parallel-qsp) include the one-third comparison and its Section 18 estimate for the loss of individual factors, the real-root upper bound and the circle estimates.

In a checkout, `python3 -BSO build.py --write` makes the PDF and archive after two clean builds agree. `python3 -BSO build.py --match` rebuilds the archive and checks the PDF bytes on the same TeX installation. To build from the archive alone, run pdfLaTeX on `terminal.tex` three times from the archive root with shell escape disabled. Both figures use TikZ.
