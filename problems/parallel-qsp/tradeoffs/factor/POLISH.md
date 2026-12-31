# A checked alternative to cyclic assignment

Use `--backend polish` on root inventories with at most 256 slots. It accepts real and complex roots, repeated sites, rational squared heights, a degree cap, unused capacity and the optional `radius` restriction. It uses the standard library. For prescribed degrees use [prices](../prices/README.md). The automatic routing policy is unchanged.

**The guarantee is relative to the existing cyclic route.** The checker reconstructs the cyclic allocation. If a different plan is saved, its product of factor norms has a strictly smaller certified upper bound than the lower bound for the cyclic product. Overlapping bounds keep the cyclic choice. A better feasible plan need not be optimal.

[Run the example](#try-it) · [Read the certificate](#what-is-certified) · [Inspect all ten records](polish/results.csv) · [Reproduce the comparisons](#reproduction)

![Logarithmic cost comparison. Nine of ten cases improved on cyclic. On the remaining case the two choices coincide.](polish/comparison.svg)

## Try it

Run in `tradeoffs/factor` in the full checkout. The examples below use Python 3.12. The first input has 1,024 distinct sites and eight slots at degree cap 128. Its automatic route is cyclic. The new assignment has a certified common maximum, so the optimal cost is exactly one.

```sh
out=$(mktemp -d)
python3 -BSO factor.py inspect polish/mixed1024.json
python3 -BSO factor.py solve polish/mixed1024.json "$out/mixed.json" --backend polish --exact
python3 -BSO factor.py verify polish/mixed1024.json "$out/mixed.json" --exact --probes --json
```

For an existing record the checker reconstructs the plan without running the heuristic. For example, use the supplied oscillatory case.

```sh
python3 -BSO factor.py verify polish/wave.json polish/wave.proof.json --probes
```

The four selected degree-16 factors have cost between 13.625762736588662 and 13.625762736588667. This is a feasible certificate. Adding `--exact` or `--search` returns exit 4 because this record does not prove a global choice. Optimality is reported only if the factor norms have a proved common maximum, all factors are proportional powers of one base product, or the degree cap forces the result.

To split work over multiple invocations use `--steps`. Stage zero saves the cyclic table with its norm witnesses. Each subsequent pass tries to improve the current table. The solver can stop early when the assignment is already proved optimal. A paused, checked result returns exit 3.

```sh
python3 -BSO factor.py solve polish/cloud.json "$out/cloud.json" --backend polish --steps 0
# Exit 3 is expected here.
python3 -BSO factor.py solve polish/cloud.json "$out/cloud.json" --resume --steps 1
# Exit 3 is expected again.
python3 -BSO factor.py solve polish/cloud.json "$out/cloud.json" --resume
```

The resume path checks the existing record before reuse. Use a new output path for changed precision, input or solve settings. `--bits` ranges from 8 through 4096 with default 48. Increasing it narrows the continuous intervals and can help resolve a tiny improvement.

## What is certified

The target for root data is the normalized squared modulus of a monic amplitude. For a root $a+i b$, the input column stores $(a,h)$ with $h=b^2$. Thus the squared distance $Q(x)=(x-a)^2+h$ is rational at every rational test, even with irrational $b$. Each nonnegative integer row gives the counts of the corresponding linear factors. Rows can repeat. The degree cap and optional radius are enforced on every row. Their weighted column sums reproduce the pooled root inventory exactly, hence their squared-modulus product reproduces the monic squared response on the entire real line. Dividing one amplitude by the full-product norm supplies the normalization.

The outer record format is `pqsp-factor-3`. Inside it, `polished-counts-1` holds the bit request, stage, sorted table of `[repetitions, row]` and dyadic witness numerators. The first witness is for the full amplitude. Then come the distinct factor rows from the selected and cyclic plans, sorted lexicographically and omitting a duplicate of the full row. All witnesses use the same denominator `2**subdivision.grid_power`. The checker recomputes the upper bounds. A changed stage flag cannot make a feasible plan optimal.

The [proof reader](polish_check.py) checks both count tables, all witness locations and the comparison on the entire interval. It imports neither the proposal search nor its finite-grid scores. A certificate can also be independently created from another plan with suitable witnesses as long as the same feasibility and improvement tests pass. This verifies the assignment. It does not authenticate how it was found. The `comparison` entry in the JSON report gives the cyclic bounds, its trial count, and the result of the comparison.

### Continuous upper bound

For a row of multiplicities $m_i$ let $F(x)=\prod_i Q_i(x)^{m_i}$ and $L(x)=\tfrac12\log F(x)$. For any positive reference values $T_i$,

$$
L(x)\le \frac12\sum_i m_i\log T_i+
                 \frac12\sum_i m_i\,\frac{Q_i(x)-T_i}{T_i}.
$$

This follows from $\log u\le u-1$. The right side is convex in $x$ and its maximum on a cell lies at an endpoint. The [subdivision code](chord.py) takes $T_i$ equal to the value at the midpoint, adding the squared cell half-width if that value is smaller than the squared half-width. The addition avoids near-zero divisors. An unclipped midpoint also provides a valid lower sample. The endpoint corrections are summed **before** maximizing over the two ends, preserving cancellations between factors. Upper rounding is by a floor for each term followed by adding one integer unit per active site.

An alternative on cells touching $-1$ or $1$ is tangency at that endpoint. If the total correction at the other end is proved nonpositive, the polynomial has a maximum at that endpoint on the cell. A global endpoint equality is used only when every other cell is rigorously dominated as well.

For each positive row degree at most $n$, let $b$ be the requested bits plus the bit length of $k$ plus four. Use grid denominator $G=2^{b+2\operatorname{bitlength}(n)+8}$. At the last grid spacing, if the global maximum of $F$ belongs to that cell then Markov's derivative inequality gives

$$
F(x_\mathrm{end})\ge(1-4n^2/G)\max_I F
$$

at either end. Thus the extra half-log error is at most $4n^2/G<2^{-b}/64$. Earlier cells are settled by the convex bound when it is at most a quarter of a $2^{-b}$ unit above the current lower bound for the product of the numerators. A verifier uses the supplied fixed witness and rejects a failed bound. The maximum of 500,000 visited cells applies to each row. A solver limit is an error. No claim follows from an unfinished subdivision.

### Integer rounding inside the norm oracle

After scaling to the grid each $Q_i$ has a fixed integer denominator across the search. The proof uses the integer [half-log enclosure](../triangles/software/peak.py), which rounds down within two units at the working precision $p$. To avoid a large product, the positive integer numerators with multiplicities up to six are multiplied sequentially, truncating a mantissa to $p$ bits from below as needed and recording the omitted binary exponent. This truncation loses at most one working half-log unit at each step. Indeed if the retained integer is $m\ge2^{p-1}$, the half-log discrepancy is bounded by $1/(2m)\le 2^{-p}$. Larger multiplicities multiply the log intervals directly, without expansion.

If $s$ bounds the bit lengths of the individual numerator values, the sum of omitted binary exponents is at most $ns$. The total half-log enclosure error in integer units, including multiplicities, evaluation of half-log two, denominators and cell corrections, is bounded by $2ns+8n+8$. The implementation takes
$p=b+7+\operatorname{bitlength}(n(s+8)+8)$.
Hence the accumulated rounding allowance is below $2^{-b}/32$. Together with the cell and last-grid errors this gives a log-norm interval of at most two $2^{-b}$ units after outward rounding. The desired log-cost width follows by adding at most $k$ row bounds and subtracting the full norm.

The reader has one additional test for common peaks. Suppose every row consists of pairs at $c-r,c+r$ with equal squared height $h$. For $t=x-c$ the pair's squared modulus differs from its value at $c$ by $t^4-2(r^2-h)t^2$. If $c\in I$ and $2(r^2-h)\ge(1+|c|)^2$ for every pair, all rows peak at $c$ and $K=1$. This generalizes the elementary reflection calculation in [the earlier peak study](../software/peak_check.py).

## How proposals are made

[The search](polish_search.py) starts from the exact cyclic table. It tries at most two passes. Both use integer log scores on an endpoint-refined rational grid augmented by the current verified peak witnesses. The second pass increases grid density and changes the merge order. Large compressed counts also trigger more samples near endpoint peaks. This grid may miss a narrow maximum, which is why acceptance always uses continuous bounds.

1. **Merge groups of sites.** Begin with either the floor or ceiling of each mean count in each slot. For a subtree of the site list, subtract the sum of its site profiles from $k$ times the profile of each partial row. These differences add when disjoint subtrees merge. Adding the full profile scores a provisional row as if all as-yet-unassigned sites were divided uniformly. Pair rows of the two subtrees by minimum-cost perfect matching, minimizing a sum of maxima of these scores. Forbid edges that make the combined partial degrees differ by more than one. Opposite ordering of the two degree lists always gives a feasible matching. For more than twelve rows restrict the assignment to blocks of at most twelve in that feasible order.
2. **Retain useful initial choices.** Compare the merged table with the current plan and a folded sweep of the remainder counts in coordinate order. The latter adapts the indexed snake rule in [assign.py](../software/assign.py). Discard it when a turn violates the count radius. Reflection pairs are kept whole when the preceding common-peak condition and the degree cap permit.
3. **Exchange integer counts.** Prioritize pairs of rows whose maxima are far from coinciding in value. Use the contrast of their active probes to shortlist directions. Along a direction the sampled cost is a sum of two maxima of affine functions of the integer step. Use convexity to bracket and bisect a minimum without visiting every copy. An unused degree is a constant-factor column in these moves.
4. **Allow joint moves.** A one-site exchange can overshoot. Split the active contrasts at the two largest gaps and try simultaneous changes in three groups, up to twelve units in a group. For unchanged or promising totals, also sort within a group at the active pair, which can move many copies at once. Check the resulting score on every sample before accepting a local move. This is related to the [specialized endpoint allocation](../../software/packet_split.py), but the groups here depend on current peaks of two arbitrary rows and have no prescribed endpoint geometry.
5. **Reject an unproved improvement.** Enclose the continuous norm of each distinct proposed row. Accept only if its combined upper log bound is strictly below the lower bound of the previous plan. The checker separately compares the saved table with the canonical cyclic plan. The common denominator of the cost cancels in either comparison.

The search stores site counts, with no list proportional to the total degree. With $s$ sites, $k$ slots and $G_s$ samples, a merge level uses blocks of bounded size and part of the profile table. Storage is dominated by the $sG_s$ sample entries, $ks$ counts, the active merge stack and a list of at most $k(k-1)/2$ slot pairs during improvement. Costs still depend on integer bit lengths. The continuous check uses work proportional to the number of active sites per visited cell up to integer-arithmetic costs. Products with many nearly equal local maxima may need many more cells than the examples with a single peak. Large $k$ with few row types may be better served by [the compressed row solver](ROWS.md).

## A windowed purity measurement

For the density operator $\rho$, consider

$$
\operatorname{Tr}\left(\rho^2\exp[-\tau(\rho-I/4)^2]\right),
\qquad \tau=8.6371 .
$$

This weights the squared eigenvalues more strongly near $1/4$. A polynomial with a certified uniform approximation on $[-1,1]$ suffices because $\sum_i\lambda_i^2\le1$ for the eigenvalues of a density operator. The example deliberately uses a root list that makes a two-way split simple to verify. It makes no claim about the minimum degree needed to approximate this function.

The [input](polish/purity.json) has 128 pairs centered at $c=1/4$. Pair $j$ has offsets $\pm r_j$ with $r_j=4+j/128$ for $0\le j<128$. Its imaginary height $b_j$ is zero for even $j$ and $3r_j/5$ for odd $j$. Write $y=(x-c)^2$ and $d=(1+|c|)^2$. The squared modulus of the pair, divided by its value at $c$, is

$$
1-\gamma_j y+\sigma_j y^2,\qquad
\gamma_j = \frac{2(r_j^2-b_j^2)}{(r_j^2+b_j^2)^2},\qquad
\sigma_j = \frac{1}{(r_j^2+b_j^2)^2}.
$$

As $0\le \sigma_j d \le \gamma_j$ and $\gamma_j d<1$, every pair peaks at $c$. The normalized squared response $R$ is the product of these 128 quadratics in $y$. Grouping whole pairs yields cost one.

To bound the approximation, put

$$
\Gamma=\sum_j\gamma_j,\qquad
B=\sum_j \max\left(\sigma_j,\frac{\gamma_j^2}{2(1-\gamma_j d)}\right),\qquad
\lambda=\Gamma-Bd>0.
$$

For $u=\gamma_j y-\sigma_j y^2$, the logarithm remainder $-\log(1-u)-u$ lies in $[0,u^2/(2(1-u))]$. Its difference from $\sigma_j y^2$ is bounded in absolute value by the larger of the two upper bounds. Thus $|\log R+\Gamma y|\le B y^2$. Both $\log R$ and $-\Gamma y$ are at most $-\lambda y$. Apply the mean value theorem to the exponential and use $\max_{y\ge0} y^2 e^{-\lambda y}=4 e^{-2}/\lambda^2$ to get

$$
|R(x)-\exp(-\tau y)|\le\frac{9B}{16\lambda^2}+d|\Gamma-\tau|
\le\frac{2193}{500000}.
$$

The [rational calculation](polish_cases.py) checks the hypotheses and rounds the last bound upward to a multiple of $10^{-6}$ in `gaussian`, called by `polish_study.py`. The allocation verifier takes `--tail` as a supplied bias allowance.

```sh
python3 -BSO factor.py verify polish/purity.json polish/purity.proof.json --exact --tail 2193/500000
```

At additive error $1/40$, failure probability $1/20$ and this bias reserve, the [range budget](README.md#from-a-split-to-an-estimator) drops from **33,586,502,000** sufficient trials under cyclic assignment to **17,363** for the unit split. With two copies and parallel query depth 256 per trial, the latter uses 34,726 copies and at most 8,889,856 walk calls. The comparison fixes this polynomial and this ideal estimator. Sampling variance, alternative estimators, circuit synthesis, state preparation and other implementation costs need separate analysis. Neither trial count is a lower bound.

**A sharper calculation for this filter** uses the constraint that the eigenvalues sum to one. The [rank-four extrema and their certificate](purity/README.md) give 12,288 sufficient ideal trials for the unit split, or 12,043 when adding 0.00024819631672036 to the final sample mean and using the stated bias reserve. The allocation stays the same. The factorizer verifies the arithmetic with a supplied reserve. The separate checker proves the reserve.

## What the comparisons show

These ten [deterministic cases](polish_cases.py) exercise specific features. They are a selected benchmark, with examples used during development. Nine inputs go to cyclic by default and `five` goes to the compressed row solver. There are nine strict gains over cyclic, including eight on automatic cyclic inputs. The other case retains the cyclic assignment. Six results directly prove an optimal unit split.

| Input | Sites | Slots | Degree cap | Cyclic $K$ | Selected $K$ | What is checked |
|---|---:|---:|---:|---:|---:|---|
| [five](polish/five.json) | 5 | 4 | 16 | 10,312.975 | 4.31414 | Matches the exact row optimum |
| [mixed32](polish/mixed32.json) | 32 | 4 | 8 | 10.377 | 1 | Unit |
| [mixed128](polish/mixed128.json) | 128 | 8 | 16 | 48.833 | 1 | Unit |
| [slack](polish/slack.json) | 179 | 6 | 32 | 9.707 | 1 | Unit with 13 unused degrees |
| [purity](polish/purity.json) | 256 | 2 | 128 | 37.294 | 1 | Unit at an interior maximum |
| [counts](polish/counts.json) | 25 | 6 | $10^{12}+12$ | 510.875 | 1 | Unit within count radius $1/2$ |
| [tilted](polish/tilted.json) | 40 | 2 | 65,536 | 1.000000000233 | 1.000000000233 | Retained |
| [cloud](polish/cloud.json) | 40 | 2 | 65,536 | 89.841 | 9.89467 | Matches the exact packet optimum |
| [wave](polish/wave.json) | 64 | 4 | 16 | 3,245.453 | 13.62576 | Strict gain, optimum unknown |
| [mixed1024](polish/mixed1024.json) | 1,024 | 8 | 128 | 98.617 | 1 | Unit |

Values in the table are rounded for readability. See the [outward bounds and trial budgets](polish/results.csv) and [alternative assignments](polish/alternatives.csv). The large counts in `counts` are compressed. The 1,024 distinct columns in `mixed1024` exercise a different dimension of the calculation.

The [comparison script](polish_compare.py) checks the actual rows against the separate [five-site proof](cases/five.json) and the two-slot [packet proof](../../packets/lines/cloud-5.json). For the latter, one matched row forces the other by conservation of counts. It runs the packet checker in a separate interpreter with the same ordered input. Those two optimality statements need the additional proofs. The saved `polish` records alone give feasible results.

The same script can also run the earlier [angle](../software/angles.py) and [indexed assignment](../software/assign.py) methods. The indexed proposals use floating-point coordinates. Every returned assignment is priced on the original rational squared distances with the continuous checker. On `mixed32` the earlier exchange also finds a unit split. On `wave` both snake and exchange attain the same checked cost as `polish`. There is no demonstrated gain over those methods on these two inputs. The new route handles compressed repeated sites and count restrictions directly.

### An additional seeded comparison

A [second set of twelve cases](polish/panel.csv) was generated after fixing the search procedure. Each uses 192 distinct sites with eight slots at degree cap 24. There are 64 real sites and 128 nonreal ones. The [generator](polish_cases.py) uses seed 240919043. Within each case it samples distinct coordinates $u$ on a uniform rational grid in $(-1,1)$. Four cases use $u$ itself. Four move it toward the nearer endpoint by taking magnitude $1-(1-|u|)^2$. Four place the roots in the outer halves by taking magnitude $(1+|u|)/2$. Both maps preserve sign, taking zero to the nonnegative branch.

All twelve inputs automatically choose cyclic, and all twelve strict improvements pass the continuous comparison. Three results are certified unit splits. The four outer-half cases illustrate why exact checks matter. All selected costs are below 1.00043, and all their certified lower bounds are strictly above one. There is no global optimality claim for these four. The table includes every generated instance. It tests three particular distributions.

### Exact small optima and failure cases

[The test suite](polish_tests.py) checks 60 seeded small instances by comparing exact rational squared costs over 8,400 unlabeled partitions. Each real part satisfies $|a|\le1/3$. With $Q(x)=(x-a)^2+h$ and $w=(1-x)/2$, the identity

$$
Q(-1)Q(1)-Q(x)\big(wQ(1)+(1-w)Q(-1)\big)
=(1-x^2)(1+h-3a^2+2ax)\ge0
$$

bounds each $Q(x)$ by the weighted harmonic mean of its endpoint values. The weighted geometric mean is at least that large. Multiplication therefore bounds any row by its larger endpoint value. This gives an exact reference calculation independent of subdivision. See also the broader [vertical strip lemma](../strip/scalar.tex).

Cyclic found an optimum on 22 of 60 instances. The new route found one on 58, with 44 certified by its own records. It strictly improved 38 of the cyclic assignments. The largest observed squared ratio $K^2/K_{\min}^2$ was about 1.13245. The two misses rule out exactness of this heuristic even in that small class.

Other tests compare 90 norm intervals with the existing [peak algorithm](../triangles/software/peak.py), check small assignments and line minima exhaustively, and exercise interruption, malformed files and a feasible inferior split supplied with valid norm witnesses. The latter must fail the cyclic guard.

### Timing observations

The [paired timings](polish/route-times.csv) are one same-process run per route on CPython 3.12.16, arm64, at 48 bits. CPU seconds below include a verification before saving in the solve column. Verify is a separate read. The cyclic comparison intervals from the two norm routines overlap in each case.

| Case | Cyclic solve | Polish solve | Cyclic verify | Polish verify |
|---|---:|---:|---:|---:|
| five | 0.0265 | 0.0801 | 0.00394 | 0.0109 |
| mixed32 | 0.1285 | 0.0281 | 0.1213 | 0.00933 |
| cloud | 2.189 | 0.511 | 2.158 | 0.133 |
| wave | 4.410 | 0.320 | 4.315 | 0.0846 |

On `five` the original cyclic route is faster. The shorter times on the other examples include a change in the norm algorithm. [The ten-case run](polish/timings.csv) took 1.306 CPU seconds to solve `mixed1024` and 0.159 to check its 44,819-byte record. Wall times were 60.012 and 9.772 seconds on a heavily shared host. Both types of time are in nanoseconds in the CSV files. These samples exclude interpreter startup. They give no general speed guarantee.

## Reproduction

Run from the full checkout. These commands use only Python's standard library.

```sh
python3 -BSO polish_study.py
python3 -BSO polish_tests.py
python3 -BSO polish_compare.py
python3 -BSO polish_chart.py
```

The first command regenerates the inputs in memory and rechecks all ten proofs against `results.csv`. The third rechecks the two earlier optima. The fourth compares the generated chart with the recorded SVG. Fresh generation uses new paths.

```sh
out=$(mktemp -d)
python3 -BSO polish_study.py --make "$out/fresh"
cmp polish/results.csv "$out/fresh/results.csv"
python3 -BSO polish_timing.py "$out/routes"
python3 -BSO polish_study.py --panel --make "$out/panel"
cmp polish/panel.csv "$out/panel/results.csv"
python3 -BSO polish_study.py --panel --root "$out/panel"
```

If interrupted, repeat the study command with `--resume`. Completed records are verified before reuse. Per-case `.time.json` files in the fresh directory support resuming. Timings vary on every run.

To include earlier indexed proposals, install the [optional NumPy dependency](../software/requirements.txt) and omit `-S`. The saved comparison used NumPy 2.3.5. Candidate choices may vary with the numerical environment.

```sh
python3 -BO polish_compare.py --indexed --root "$out/fresh" --csv "$out/alternatives.csv"
```
