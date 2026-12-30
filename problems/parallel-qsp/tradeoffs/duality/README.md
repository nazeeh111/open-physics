# Sharp two-factor powers for polynomials with sparse roots near an interval

[Paper](duality.pdf) · [LaTeX, rational data and verification programs](arxiv/duality.tar.gz)

The question is how badly separate normalization can hurt after choosing the factors optimally. For a complex polynomial $P$ of degree $n$, split its roots among $k$ groups whose sizes differ by at most one. Write $P_j$ for the factors and let every norm be the maximum absolute value on $[-1,1]$. The cost of a split is

$$
 \frac{\prod_j\|P_j\|}{\|P\|}.
$$

Write $K_k(P)$ for the least cost over these splits. A repeated root can go into several factors. A single occurrence has to go into one. Figure 2 shows how one exceptional root can make one factor largest exactly where the full product vanishes.

## Main results

**Two balanced factors.** If at most $n^{o(1)}$ occurrences lie within distance $R=n^{-o(1)}$ of the interval, the worst power of $n$ is $1/2$. If all roots are also at distance at least $n^{-o(1)}$ from both endpoints, the power is $1/4$. The notation $n^{o(1)}$ permits growth slower than every positive power of $n$. The number of distinct roots farther away is unrestricted. Both lower bounds use just one nearby root. Theorem 1.1 also allows arbitrarily large multiplicities at additional nearby sites under a local count condition, and covers $k=n^{o(1)}$.

**One nearby occurrence.** For fixed $0<R\le 1/10$, allow at most one occurrence within distance $R$ of the interval. Require all roots to stay at least $d$ from the endpoints, where $0\le d\le1$. Put

$$
 A=\max(\sqrt n,\min(n,1/d)),
$$

with $1/0=+\infty$. Let $W$ be the worst optimal cost in this class. Theorem 1.3 gives $1+\log W\asymp_R r_0+\gamma\log A$. In fact $W$ is within constants depending only on $R$ of $A^\gamma$ whenever $r_0\le c_R\log n$ for a sufficiently small $c_R>0$.

| Factor degrees | $r_0$ | $\gamma$ |
|---|---:|---:|
| Balanced among $k$ slots | $k$ | $1-1/k$ |
| Any allocation with degree at most $q$ in each slot, $q\le n\le kq$ | $\lceil n/q\rceil$ | $(n-q)/(n-1)$ |

At balance with two slots, the order is $n^{1/4}$ for $d\ge n^{-1/2}$, $d^{-1/2}$ for $1/n\le d\le n^{-1/2}$, and $\sqrt n$ below that. Figure 1 compares these transitions across choices of degree.

These results concern particular root distributions. The sharp power for arbitrary complex roots is open. The main proof uses a minimax argument, Jensen's formula, Green's identity and rounding by local moments. The accompanying programs verify the stated finite examples and selected proof steps. They do not implement a general minimax algorithm or formalize the proof in Lean.

## Reproduce the comparisons

Use Python 3.12 and the standard library. Start in this directory in the repository, or in `anc/` after extracting the archive.

~~~sh
python3 -BSO software/examples.py
python3 -BSO software/invariants.py
python3 -BSO software/cap_checks.py
~~~

[The first program](software/examples.py) independently recomputes the eight records in [the case file](cases/examples.json) and the plot data. It uses integer powers and Bernstein inequalities over continuous intervals. Samples in the figures are for display only. It certifies the following minima at two factors, rounded to six decimal places.

| Amplitude degree | Endpoint example | Interior example | Interior allocations checked |
|---:|---:|---:|---:|
| 16 | 4.387300 | 2.208179 | 15 |
| 32 | 5.982072 | 2.519842 | 31 |
| 64 | 8.268462 | 2.924900 | 63 |
| 128 | 11.531906 | 3.428976 | 127 |

The cases use rational parameters bracketing the calibrations of Section 2, with interior height $1/5$. Use `--write` only to replace the case file and figure data in a working copy. [The invariant checks](software/invariants.py) cover color counts, signs of the rational derivative, shell integrals, random moment moves, local zeros and poles, and a rational family of Green identities. [The cap checks](software/cap_checks.py) compare 142 optima with 46,978 assignments, verify 70 continuous intervals and reject 26 malformed inputs or altered records.

## Try a degree cap

For the endpoint family in Section 2.3, the [cap program](software/cap.py) builds a factorization certificate for the requested $n,k,q,d$. The arguments are the amplitude degree $n\ge16$, the number of slots $k\ge2$, the cap $q$ with $1\le q\le n\le kq$, and a rational clearance $d$ satisfying $0\le d\le1/\sqrt n$. The program expects trusted local inputs. Very large exponents can require large integers. The example uses the lower point of a fixed 48-bit grid, so it can be much easier than the exact asymptotic calibration at extreme degrees. If the grid index is zero both endpoints maximize the ordinary factor and the cost is one.

~~~sh
python3 -BSO software/cap.py 64 4 16 1/32 --check cases/cap-16.json
python3 -BSO software/cap.py 64 4 24 1/32 --check cases/cap-24.json
python3 -BSO software/cap.py 65 4 17 0 > odd.json
python3 -BSO software/cap.py 65 4 17 0 --check odd.json
~~~

For the same 64 roots the [cap-16 split](cases/cap-16.json) has degrees 16, 16, 16, 16 and cost about 14.0211. The [cap-24 split](cases/cap-24.json) has degrees 24, 24, 16, 0 and cost about 9.0292.

To recover the factors from a certificate let $a$ be `grid_index` divided by `grid_denominator`, $z=-a+i$ and $w=1-d$. Take

$$
 U(x)=\frac{x-z}{-1-z},\qquad V(x)=\frac{x-w}{-1-w}.
$$

Use $V U^{q-1}$ once, then $U^q$ for each ordinary full slot, $U^t$ for a positive final degree $t$ if present, and $1$ for every unused slot. The squared modulus of the full product is $|V U^{n-1}|^2$ and its interval maximum is one. The optimal multiplier $K^2$ is `B_squared` raised to `K_squared_exponent`. The displayed integer `floor_K_times_10_to_9` is $10^9 K$ rounded down to an integer.

The field `sufficient_trials` is $\lceil 80{,}000 K^4\rceil$ for error 0.01 and 95% confidence under the ideal bounded independent trial model in Section 12.2. It assumes the normalized factors can be implemented. It is a sufficient bound, with no claim of necessity, gate complexity or optimal sample count.

## Build

Run pdfLaTeX three times on `duality.tex` without shell escape from the archive root. The bibliography and vector figures are local. In a checkout, `python3 -BSO build.py --write` regenerates the archive and PDF once two clean compilations agree. Use `python3 -BSO build.py --match` to verify the committed PDF against an archive build on the same TeX installation and fonts.
