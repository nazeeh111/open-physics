# Angular root counts and uniform approximation in parallel quantum signal processing

[Read the paper](scales.pdf) or [download the LaTeX source and reproducible checks](arxiv/scales.tar.gz).

## What controls the cost

Consider a degree-$n$ polynomial on $[-1,1]$. Write each root as $\cos(\phi+ib)$ with $0\le\phi\le\pi$. Suppose every sliding angular interval of length $g$ contains at least $m$ roots of height $|b|\le g$, with $1/n\le g\le1$.

For $k\ge2$ factors of degrees at most $\lceil n/k\rceil$, set $D=ng/\min(k,m)$. The least product of the individual norms divided by the full norm is at most

$$
(C D^{1-a})^{k-1}.
$$

The constants $C$ and $a>0$ are absolute. One angle per window suffices for the scale $ng$. At least $k$ angles per window give $ng/k$.

A normalized globally nonnegative real response of degree $2n$ can be approximated within $\delta$ by one such response of the **same exact degree**, preserving evenness if present. Its direct cost obeys the displayed bound with $D=1+(1+\log(1/\delta))/k$. The log order in precision and width was already known at saturation for a more permissive output class in [Polynomial factorization and measurement tradeoffs, equation (7)](https://github.com/nazeeh111/open-physics/blob/c4c8734e8401389fec833102eefbdf7ef170109e/problems/parallel-qsp/tradeoffs/paper/tradeoffs.pdf). The new bound specifies a power strictly below one in the base, uniformly in width. Section 11 gives a lower power with uniform constants using the separated roots of [Stability, Section 8.3](https://github.com/nazeeh111/open-physics/blob/c4c8734e8401389fec833102eefbdf7ef170109e/problems/parallel-qsp/paper/stability.tex#L2381).

The proof combines the radial averaging rule and primary groups of [Sparse angular meshes](https://github.com/nazeeh111/open-physics/blob/c4c8734e8401389fec833102eefbdf7ef170109e/problems/parallel-qsp/paper/mesh.pdf) with the local variation and rounding estimates of [A power saving for balanced polynomial factors](../saving/saving.pdf). Section 10 uses the same original tests at all nodes of a splitting tree. A discrepancy bound against smooth functions makes enough local roots available in every descendant even when the width is arbitrarily large.

The constants are unsuitable as numerical thresholds. Neither the optimal power nor a lower bound for the cost of a general quantum algorithm follows. The source package includes an exact mesh search and finite diagnostics. It contains no formal verification of the full analytic proof.

## Find the best guaranteed angular scale

Use Python 3.12 with the standard library from this directory, or from `anc/` after extracting the source archive.

```sh
python3 -BSO software/mesh.py cases/boxes.json
python3 -BSO software/check.py
```

The JSON object has exactly two fields, an integer `k` and a list `roots`. Each row holds the lower and upper angular endpoints and an upper bound on angular height, **all divided by $\pi$**. Use integers or rational strings. A repeated occurrence needs a repeated row. For example, `["1/5","21/100","1/20"]` means $\pi/5\le\phi\le21\pi/100$ and $|b|\le\pi/20$. A point has equal angular endpoints.

The [mesh program](software/mesh.py) returns the exact minimum of $D/\pi$ over admissible guaranteed counts. It handles all independent choices in the boxes. It assumes the supplied bounds are valid and does not infer angular enclosures from coefficients. The output includes the minimizing count, the width divided by $\pi$, the eligible one-based row indices, and the minimum scaled width for each count from one to $\min(n,k)$. A null entry means no guaranteed width with $g\le1$. Ties are broken by smaller width, then smaller count.

| Input | Roots | Factors | Best $m$ | $g/\pi$ | $D/\pi$ |
|---|---:|---:|---:|---:|---:|
| [Figure 1](cases/example.json) | 30 | 3 | 2 | 1/10 | 3/2 |
| [Independent angle errors](cases/boxes.json) | 30 | 3 | 2 | 51/500 | 153/100 |
| [Chebyshev](cases/chebyshev1.json) | 12 | 2 | 1 | 1/12 | 1 |
| [Repeated Chebyshev](cases/chebyshev2.json) | 24 | 2 | 2 | 1/12 | 1 |

In Figure 1 each angular cell has three positions, at 0.20, 0.55 and 0.80 of its length. Their heights are respectively 0.30, 0.75 and 1.65 times that length. The second input permits every angle to move independently by $\pi/1000$. The last two lists attain costs $3+2\sqrt2$ and one despite identical best $D$. Thus a mesh certificate and an optimal partition answer different questions.

## What the checks establish

[The checks](software/check.py) use exact integers and fractions for the four inputs, 512 additional lists on a 48-tick lattice, 34,889 vertex pairs and all 108,289 legal orientations, 40,008 propagation and packing inequalities, and 208 brackets for the lower construction. Twelve malformed inputs check the rejection of invalid rows, duplicate keys and other input errors. The angular sweep is compared with all events and the intervals between events. The separate experiment on global first moments uses floating point. Its sums illustrate why unsigned addition can lose a factor depending on the number of primary intervals. The checks do not simulate the entire asymptotic proof.

## Typesetting

Run pdfLaTeX three times on `scales.tex` without shell escape. Figures are native TikZ. In a checkout, `python3 -BSO build.py --write` produces the archived sources and compares clean builds with and without the ancillary files. Use `python3 -BSO build.py --match` on the same TeX distribution for a byte-for-byte check.
