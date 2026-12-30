# Optimal polynomial factorization at two sites and the cost of a third

[Read the paper](near.pdf) · [LaTeX source](near.tex) · [Source and data archive](arxiv/near.tar.gz)

Give the allocator two multiplicities, a degree cap and a number of parallel slots. It finds one optimal split that works for **every pair of root locations**. The certificate is a triangle of three integer pairs. No root finding or grid search is involved in choosing the split. A separate reader can bound the cost over all of `[-1,1]` for particular complex roots.

The paper also treats the worst case over three root locations when the cap approaches the full degree. Those estimates are asymptotic. The twenty-six finite three-site certificates prove optimality for particular tied examples. The implementation for three sites is restricted to those families.

## Try it with 72 roots

From this directory, or from `anc/` in the extracted archive, run these commands with Python 3.12 and its standard library.

~~~sh
python3 -BSO software/universal.py 72 28 10 9
~~~

The arguments are total degree `n`, count `m` of the first root, available slots `k` and cap `q`. The second root has multiplicity `n-m`. One output row means `[number of slots, degree per slot, first count per slot]`.

~~~json
{"triangle":[[8,3],[7,3],[5,2]],"rows":[[6,8,3],[2,7,3],[2,5,2]]}
~~~

| Slots | First count | Second count | Degree |
|---:|---:|---:|---:|
| 6 | 3 | 5 | 8 |
| 2 | 3 | 4 | 7 |
| 2 | 2 | 3 | 5 |

For chosen sites $z_1,z_2$, a row of degree $d$ and first count $i$ gives the monic factor $(x-z_1)^i(x-z_2)^{d-i}$. The counts prove exact reconstruction of the entire monic amplitude, including repeated roots. An empty slot contributes one.

To record an allocation and check it without repeating the search, use a fresh file name.

~~~sh
python3 -BSO software/universal.py 72 28 10 9 > split.json
python3 -BSO software/universal.py 72 28 10 9 --verify split.json
python3 -BSO software/norms.py 72 28 10 9 split.json --sites '[[1,0],[-1,0]]'
~~~

Use `-` instead of the path to read standard input. The certificate reader checks the three determinant relations and degree inequalities, every proposed contact, the slot total and both root totals. It never calls the search. Theorem 2.1 explains why the bound is global. In Python, use `solve(n,m,k,q)` and `verify(n,m,k,q,report)` from [universal.py](software/universal.py). The API takes exact integers. The CLI reads at most 128 KiB of certificate data and follows Python's configured integer conversion limits. The common cap and optional empty slots are essential to the algorithm. Separate degree prescriptions or bands on each count would change its feasible set.

## Read the cost for real or complex sites

~~~sh
python3 -BSO software/universal.py 72 28 10 9 |
    python3 -BSO software/norms.py 72 28 10 9 - --sites '[["7/8","1/8"],["-7/8","1/8"]]' --bits 64
~~~

A site is a pair of real and imaginary parts, in that order. Supply integer JSON values or quoted ordinary decimals and fractions. The option `--bits` sets a positive absolute accuracy in the **natural logarithm** of the norm ratio, default 48. For an interval `[a,b]` in the result, divide each endpoint by $2^p$ where `p` is the returned `denominator_power`.

* `log_norms` lists intervals for single monic factors in the row order, before applying repetition counts.
* `log_full` encloses the logarithm of the full monic norm.
* `log_K` encloses the minimum log ratio, with width at most $2^{-\texttt{bits}}$.

The reader [norms.py](software/norms.py) calls the integer stationary-point routine in [upper_checks.py](software/upper_checks.py). It checks both interval ends and encloses every interior peak by subdividing the degree-at-most-three cleared log derivative in the Bernstein basis. On each remaining interval it bounds the individual squared distances at the two ends and samples the midpoint. It refines until the combined error fits the requested precision. These bounds apply to the whole interval. They require additional arithmetic beyond the logarithmic count search. The input starts with the root counts and coordinates, so recovery of roots from approximate coefficients is outside this interface.

## Trial counts for one fixed target

Section 7 uses the polynomial $P=(x-1)(x+1)^{22}$ and the normalized response $R=P^2/\max_{[-1,1]}P^2$. For width two, the target $\operatorname{Tr}(\rho^2 R(\rho))$ is the same at every cap. With the local success effects, a controlled swap, joint success and sign, the direct payoff lies between $-K^2$ and $K^2$. These are sufficient independent trial counts at error $1/100$ and failure probability $1/20$.

| Cap | Amplitude cost $K$, rounded | Trials | Input copies |
|---:|---:|---:|---:|
| 12 | 1.95698 | 1,082,101 | 2,164,202 |
| 16 | 1.45175 | 327,708 | 655,416 |
| 20 | 1.15388 | 130,787 | 261,574 |
| 23 | 1.00000 | 73,778 | 147,556 |

[filter.py](software/filter.py) verifies the exact rational costs and the rounded-up Hoeffding budgets in [examples.json](cases/examples.json). It encloses $\log 40=5\log 2+\log(5/4)$ by rational series with tail bounds. It also checks the six widths in Figure 1. The budgets count trials of the specified readout, with no claim of necessity or hardware advantage. Circuit synthesis and state preparation are outside the calculation.

## How much is the order of three sites worth?

Section 4 fixes full slots and multiplicities $1,kq-2,1$ in order of increasing real part. Two constructions are possible. Put the two singletons together or put them in different factors. If only this order and the counts are known, joining is minimax among deterministic choices, but cannot be best on every input.

At $q=16$ the following entries are the largest ratios to the best allocation of **the same input**, rounded to five decimals. Each action is chosen before the actual locations are revealed. A supremum can hold only as a limit.

| Information available | Join the singletons | Separate them | Better fixed action |
|:--|--:|--:|:--|
| Ordered real sites in $[-1,1]$ | 1.03694 | 107.67910 | Join |
| Ordered real parts, arbitrary complex sites | 1.35619 | 107.67910 | Join |
| Counts alone, arbitrary complex sites | 130.96029 | 107.67910 | Separate |

In the last case one can improve the worst expected ratio to about 59.58723 by joining with probability about 0.45081. The adversary knows this probability and fixes the sites before the draw. This is an expectation over the allocation. The worst optimized log cost is a separate quantity.

[order_checks.py](software/order_checks.py) checks the printed values with rational isolations of the scalar equations and independently checks continuous extrema for real triples. Pass `--table` to reproduce the manuscript table or `--mix` to print optimal probabilities and expected ratios without the order promise.

## The three-site cases

With $r=n-q>0$, $r\log(n)/n\to0$, the worst optimal ratio approaches one at both two and three sites. The rate changes. For instance with a deficit of just one, the worst **log** ratios are asymptotic to $(\log n)/n$ and $(\log n)/\sqrt{3n}$ respectively, uniformly over the available widths. A lower bound for an arbitrary number of sites follows by including the examples. The upper bounds here depend on the number of sites.

Run the stored examples with no numerical solve.

~~~sh
python3 -BSO software/near_cert.py --check
python3 -BSO software/profile_check.py
~~~

The files [ties.json](cases/ties.json) and [profile.json](cases/profile.json) give the exact dyadic brackets. Divide the endpoints of each integer interval by $2^{\texttt{scale\_bits}}$. In each tied example, the multiplicities are $N,m,1$ at $b,z,1$. The parameter $\xi$ is the field `xi`. The equations in Section 5 set the two interior peaks equal and then match them with the left endpoint. Integer interval arithmetic verifies the signs on both sides of the root brackets. The height differences are strictly monotone, so these checks certify a unique choice inside each bracket. The continuous slot norms use the endpoints and critical points in the gaps. The `--check` route skips all Newton proposals. Every computational comparison deciding a claim uses integers or fractions.

The field `split` gives the two retained factors as count triples. Grouping away from the singleton provides a lower bound valid for all widths. Inequality (5.8) excludes all large minority counts in one step. For each remaining count the verifier checks only the two clipped integer neighbors of a continuous switch. Proposition 6.1 proves the switch. It then checks that a two-slot allocation realizes the global bound. The limit of 100 minority classes is a work bound for these specific examples. Reaching it would stop the computation without an optimality claim. The `tried` field counts costs evaluated after pruning. The set of feasible allocations can be much larger.

The fields `optimal_cost` and `probed_cost` enclose the log optimum and the minimum of the three-point lower test. Divide either by `scale` for the normalized comparisons. The labels `explicit`, `balanced` and `fixed` use $c_r\Xi$, $c_rT$ and $d$ as defined in Sections 5 and 6. The `u` interval gives $\log M_0$ for the balanced cases. The other cases use `null` for that field. The two normalized decimals are outward intervals rather than claims about any worst-case maximizing polynomial. The figure at degree 47 illustrates three equal maxima only.

## Reproduction

From this directory run the verification suite. The scripts use Python 3.12 and no third-party packages. They raise an error on failed checks even with assertions disabled.

~~~sh
python3 -BSO software/check.py
~~~

The main checks are as follows.

* [universal_checks.py](software/universal_checks.py) compares 10,416 inventories with 166,705 independent dynamic-programming minima of convex hinge functions. The hinges at all possible integer fractions and an affine function span the restrictions of convex functions on a fixed cap grid using nonnegative hinge weights.
* [counts.py](software/counts.py) checks all 553 possible certificate triangles through cap 13 and enumerates 84,775 unordered tables in a separate comparison. [arithmetic.py](software/arithmetic.py) checks the two-step determinant decrease through cap $2^{2048}$, the rejection of 573 malformed requests and certificates, and 36,153 finite torus packings.
* [two_checks.py](software/two_checks.py) independently enumerates integer partitions of the degree and solves the optimal first counts over each partition through degree 23. [extremal.py](software/extremal.py) uses a second dynamic program and rational signs of cleared power expressions. Together these tests check the worst-case formula and the count bounds.
* [norm_checks.py](software/norm_checks.py) compares computed log bounds at 188 small inputs with an independent expansion and Bernstein subdivision of the whole squared polynomial. It also checks three compressed costs through degree $10^{100}-1$.
* [upper_checks.py](software/upper_checks.py) verifies integer feasibility and continuous norm enclosures for selected three-site allocations. The classes include complex roots very close to each other or far from the interval. These are tests of constructions and do not assert their optimality.
* [near_cert.py](software/near_cert.py) checks 26 three-peak examples through degree $10^{72}$.

For a readable table of reconstructed examples or to regenerate the certificates, use

~~~sh
python3 -BSO software/near_cert.py --all
python3 -BSO software/near_cert.py --json
python3 -BSO software/filter.py --print
python3 -BSO software/profile_check.py --json
python3 -BSO software/profile_check.py --tex
~~~

These commands print to standard output. In generation mode, Decimal iterations suggest brackets. The subsequent exact comparisons decide whether the brackets work. The last command prints the coordinates for the left panel of Figure 2. Trigonometric sampling and the rounded coordinates serve only to draw that panel.

[printed.py](software/printed.py) matches the manuscript and README trial-count tables against exact data, checks every plotted trial count and verifies the three-site table against the stated intervals.

[cold_checks.py](software/cold_checks.py) checks that the reader handles a stored example even with proposal routines disabled. It rejects 13 alterations, exercises the two programs through standard input and rejects two deliberate CLI failures.

## Typesetting

Use PDFLaTeX three times on `near.tex` at the top level of the source bundle. The input uses the AMS class, Latin Modern, mathtools, booktabs, geometry, microtype, TikZ and hyperref. All plots are vector drawings in the source. No network, external images or bibliography engine are needed to compile it. The `software` and `cases` directories live under `anc/` in the archive.

In a source checkout, run `python3 -BSO build.py --match` to compare the archive and require the same PDF bytes. Run `python3 -BSO build.py --write` to make both files afresh after two isolated builds agree. Byte identity also depends on the TeX version and fonts.
