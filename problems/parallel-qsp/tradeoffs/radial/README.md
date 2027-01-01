# Balanced factors of real-rooted polynomials below the one-third exponent

[Read the paper](radial.pdf) · [Download the source and checks](arxiv/radial.tar.gz)

Let $P$ have degree $n$ and real roots anywhere on the line. Split its roots among $k$ factors of degrees $q=\lfloor n/k\rfloor$ or $q+1$. Each factor can attain its largest absolute value at a different point of $[-1,1]$. Write $K_k(P)$ for the minimum product of these maxima divided by the maximum of the full product.

## A uniform improvement

Theorem 1.1 proves that some absolute $\alpha<1/3$ and $C<\infty$ satisfy

$$
 K_k(P)^{1/k}\le C\left(1+\frac{M(P)}{k}\right)^\alpha,
 \qquad M(P)=1+\sum_t\frac1{(1+|t|)^2}.
$$

Each root occurrence contributes once. The same exponent applies with $1+q$ in place of $1+M/k$, allowing a change of constant. The proof gives no numerical value for the gap below one third. Examples require an exponent at least $1/4$.

Sections 6–11 give the proof. If the known upper bound were approached, the endpoint discrepancy between a factor's log modulus and its share of the full log modulus would have a rigid form. Moving root occurrences between factors reduces the loss. The final step uses a polynomial small on an interior set and large at both endpoints.

## Explicit bounds from endpoint counts

Theorems 1.2 and 1.3 use only the root counts near $e=-1$ and $e=1$. For $0<s<2$ measure the proportion of roots within distance $q^{-s}$ of $e$, multiply it by $q$, add one and take the logarithm to base $q$. Suppose these profiles converge at the continuity points of limiting profiles $f_e$.

Starting from height one, add the sizes of the downward jumps of each profile **immediately followed by a constant interval**. Include an initial drop at zero under the same rule. Let $J$ be the larger of the two sums. It lies between zero and one.

- For fixed $k$, the upper power in $K_k$ interpolates linearly from $(k-1)/4$ at $J=0$ to the earlier general real-root estimate at $J=1$. At width two this gives $(1+J)/4$.
- At width two only depths with odd counts can contribute an excess. Three roots near one end can have odd counts on depths of length $1/4$ even though $J=1$. Section 14 gives an example with upper power $5/16$.
- As $k$ and $q$ tend to infinity at any relative rate, the upper limit of $\log K_k/(k\log q)$ is at most $1/4+J/12$. If the residues of the counts modulo $k$ become uniform after division by $k$ on each fixed depth interval, Theorem 5.1 gives the coefficient $1/4$ even at $J=1$.
- Continuous profiles starting at one give $J=0$. This includes midpoint quantiles and, almost surely, independent samples from laws with endpoint probabilities $r^{\alpha_e+o(1)}$ for fixed $\alpha_e\ge0$. An endpoint atom is allowed.
- Corollary 1.4 gives the effective-count and endpoint bounds for fractional allocation. In that version a random tuple of $q$ roots must have the given root law on average.

## What the lower examples show

In Section 12 two bands near the endpoints contain slightly different numbers of roots. A single site holds all remaining roots. The paper determines the log loss per factor up to $O(1/b)$ for arbitrary positions in the bands, where $b$ is the smaller mean band count. For every $0<J\le1$ the evenly spaced examples give a joint coefficient $J/4$.

Even at $J=0$ a power loss is possible. Section 13 constructs a family with six root locations and both endpoint profiles identically one. A marker near an interior maximum forces a conflict between maxima on opposite sides of the interval. This gives power $1/8$ at width two and coefficient $1/16$ in the joint and fractional examples. The worst joint coefficient at $J=0$ lies between $1/16$ and $1/4$.

## Evaluate the coefficients

[coefficients.py](software/coefficients.py) uses rational arithmetic on the endpoint counts as functions of depth. Each entry of an input list gives the right boundary of an interval of depths and the count throughout it. Start at zero and end at two. In the example below the left count is three for $0<s<1/4$, two up to depth one and zero thereafter. Values at individual boundaries have no effect.

~~~python
from software.coefficients import coefficients

left = [("1/4", 3), (1, 2), (2, 0)]
right = [(1, 2), (2, 0)]
A, B, fixed, joint = coefficients(2, left, right, jumps=(1, 1))
print(2 * fixed)  # 5/16
~~~

The routine returns $A_{k,n}$ and $B_{k,n}$ of Theorem 1.3, the fixed-width coefficient per label and the scalar expression for growing width. These are terms in asymptotic upper bounds. A finite list alone does not determine a limiting jump profile or a limiting distribution of residues. The default budgets are one at both ends.

## Reproduce the finite checks

Run the commands below with Python 3.12 and the standard library here or in the archive's `anc/` directory.

~~~sh
python3 -BSO software/coefficients.py
python3 -BSO software/profiles.py
python3 -BSO software/residues.py
python3 -BSO software/geometry.py
python3 -BSO software/separation.py
python3 -BSO software/bands.py
python3 -BSO software/six.py
~~~

- [profiles.py](software/profiles.py) checks count profiles, rounding, quantile identities with ties and cyclic allocations.
- [residues.py](software/residues.py) checks the exact radial sweep, 134,290 ordered cuts and the formulas for averaging count residues.
- [geometry.py](software/geometry.py) checks the stability and contact estimates, positions in shrinking endpoint neighborhoods, and exact examples with moving maxima.
- [separation.py](software/separation.py) checks interpolation, joint slack over labels and localization for polynomials with distant roots.
- [bands.py](software/bands.py) certifies the two-factor optima in [the band records](cases/bands.json). The four evenly spaced rows include $q=512$, with optimum **2.799064038695** truncated to twelve decimal places. Two further rows at $q=128$ keep the band counts fixed and vary the positions. The proof of the bounds uses monotonicity at two ordered tests and exact integer products. The listed winning assignments are unique up to exchange of factors and equal copies.
- [six.py](software/six.py) reconstructs three [dyadic examples](cases/six.json) from integer formulas. Six signed tests bound every balanced split from below. A specific allocation and bounds at critical points give the upper estimate. At $N=2^{512}$ the result is **54.8741424 ≤ log₂ K₂ ≤ 54.8830418**. These bounds concern the exact rational inputs obtained by rounding intermediate quantities. Section 13 uses the analytic root locations.

Both certificate programs verify the stored inputs, results and TeX tables by default. Use `--json` to print reconstructed records or `--write` to regenerate the JSON and tables in a working copy. For the bands, distance index $i$ means distance $i/(bq)$ from the corresponding endpoint. For the six locations, divide the root and test numerators by the common denominator. Multiplicities and the signed test weights are integers.

From a checkout, `python3 -BSO build.py --write` creates the source archive and PDF after two clean builds agree. Use `python3 -BSO build.py --match` to check the existing PDF against the archive on the same TeX installation. To build from the archive alone, run pdfLaTeX on `radial.tex` three times without shell escape from the archive root. All six figures use TikZ.
