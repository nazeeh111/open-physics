# Balancing polynomial factors from endpoint distances

Choose k factors of a given polynomial on [−1,1]. Their degrees must differ by at most one. The amplitude cost K is the product of the separate sup norms divided by the sup norm of the original product. A result of one proves optimality. The solver accepts a root inventory, returns an integer allocation and supplies continuous norm witnesses.

The baseline sorts by the exact endpoint distance ratios and then deals cyclically. One assignment works for every clipping threshold. It uses no logarithms or numerical optimizer to allocate roots. The separate verifier encloses logarithms with directed integer arithmetic.

## Choose and check a plan

Start here for a new input. Run from this directory with standard Python 3.12 and keep the neighboring `comparison` folder for the two-factor alternative.

```sh
out=$(mktemp -d)
python3 -BSO cases.py graded14 > "$out/input.json"
python3 -BSO solve.py "$out/input.json" "$out/chosen.json" --bits 22 --extra
python3 -BSO confirm.py "$out/input.json" "$out/chosen.json"
python3 -BSO solve.py "$out/input.json" "$out/chosen.json" --bits 22 --resume
```

[solve.py](solve.py) runs the selector. [confirm.py](confirm.py) checks its record without calling the search. They share input handling, comparison and interval arithmetic. The plan binds the original inventory and includes the assignment in `rows`. The solver refuses to overwrite a saved result. The `--resume` option rechecks the existing plan, including whether each stored interval meets the requested number of bits. It does **not** run a new search with different options. For a larger search budget, additional alternatives or more precision, choose a fresh filename.

### How to read a result

* `optimal: true` means that the plan attains a proved minimum. A false flag leaves optimality undecided.
* `common` finds a shared endpoint. `center` places whole reflected pairs with a certified common peak. Both report a squared cost of "1". Very long center coordinates are displayed as ratios of hexadecimal integers.
* For up to 4,096 occurrences the selector can use exact endpoint products. All entries must lie in the [vertical strip](https://github.com/nazeeh111/open-physics/tree/652453e41c8185db5d124d30a5ad2fca00b7b221/problems/parallel-qsp/tradeoffs/strip) or all must pass the log chord test. The two tests cannot be mixed site by site. The squared cost $K^2$ is then a ratio of hexadecimal integers. For example, `0x19/0x1` is 25, giving amplitude cost 5. The labels `unit`, `opposites` and `residual` certify a unit optimum, an optimal pairing and a matching subset lower bound, respectively. An `endpoint` record prices a feasible split exactly and also proves optimality when every packet is a singleton. Up to 16 entries, `--budget` limits the subset search to the given number of transitions, 50,000 by default. A zero budget disables this search. No incomplete proof is used.
* `interval` encloses $\log K$ on the full interval. Multiply each integer in `log_cost` by $2^{-b}$ where $b$ is the summary field `bits`, six more than the requested precision. Divide the optional bounds in `amplitude_millionths` by one million to enclose $K$. Every submitted candidate is checked. A challenger replaces the incumbent only on a strict improvement proved by disjoint bounds. The checker certifies these comparisons in order. It does not certify that every possible candidate was submitted or that the winner is globally optimal. Reflected alternatives are tried where applicable, and `--extra` adds two clipped strategies. If a required norm check exhausts its limits, there is no successful interval plan.

The selector certifies all 60 small benchmark optima. It also matches 60 further exhaustive checks at balanced sizes. The reflected alternative was within $2\cdot10^{-7}$ of the exact optimum in relative amplitude cost on fourteen larger filters. Read the [small comparison](../small/README.md) and [filter study](../comparison/README.md) for the inputs, independent reference costs and limitations.

```sh
python3 -BSO test_plans.py
python3 -BSO test_plans.py --probes
```

## A guaranteed saving even at small degrees

[The deficit rule](guide.md) is a separate option for the bound that holds at every degree. Use it when the initial loss is small or when you want a certificate without any numerical maximization.

```sh
out=$(mktemp -d)
python3 -BSO cases.py graded14 > "$out/input.json"
python3 -BSO saving.py make "$out/input.json" "$out/saving.json" --bits 22
python3 -BSO saving.py check "$out/input.json" "$out/saving.json" --bits 22
```

Omit `--bits` on both calls to avoid all continuous norm computations. Then the reader proves the specific layout satisfies $\log K\le L-\min(7/20,\theta L)$, with $L$ the initial log loss and $\theta=(\lceil n/k\rceil-1)/(n-1)$. It does this by checking either two lower bounds on the endpoint overlap or the contents of a largest packet, plus the trivial cases. It never calls the allocator in check mode. These are sufficient criteria. A different table can satisfy the guarantee and be rejected. With `--bits` the plan additionally encloses the actual log cost and log loss. Both are in the same units as the interval summary above.

Read the [implementation and input notes](guide.md) for the exact rule. Run `python3 -BSO guarantee_test.py | diff -u expected.txt -` and `python3 -BSO test_saving.py` to replay the method and challenge the reader. The scripts use explicit checks under optimized Python. The deficit allocation attains 52 of the 60 small minima before any additional search.

## Reproduce the eleven sorting experiments

Run in this directory with Python 3.11 or later. Only the standard library is required.

```sh
python3 -BSO replay.py
```

This command regenerates all eleven layouts, checks every saved witness, rebuilds the norm records, compares the alternatives, runs the controls and checks the two expected text files. The high-precision Gaussian record is regenerated separately within the same run. For a shorter replay use `python3 -BSO study.py --case graded18 --match`. Remove `--match` to verify saved witnesses without searching for replacements. Tests here used Python 3.12.16.

## Try the sorting algorithm alone

```sh
out=$(mktemp -d)
python3 -BSO cases.py graded14 > "$out/input.json"
python3 -BSO endpoint.py "$out/input.json" "$out/plan.json" --bits 22
python3 -BSO certify.py "$out/input.json" "$out/plan.json"
python3 -BSO endpoint.py "$out/input.json" "$out/fixed.json" --fixed
python3 -BSO certify.py "$out/input.json" "$out/plan.json" --challenger "$out/fixed.json"
```

The optional comparison checks both certificates. It selects the alternative only if its upper bound is strictly below the default lower bound. The fixed cutoff wins on `graded14`, and the default wins on `graded18`. Neither variant dominates. Try `--adaptive` for dyadic clipping, `--signed` for the single signed list and `--pivots` for the earlier regular-entry algorithm.

A certificate binds the input by SHA-256 of canonical JSON with sorted keys, compact separators and ASCII escaping. The solver serializes the full result before creating a fresh output file. It refuses to overwrite a prior result. The ordinary certificate format `ends-4` uses integer grid indices. If any witness exceeds 2,048 bits, `ends-5` uses canonical signed hexadecimal strings for all grid indices. The checker reconstructs the same format. This avoids exceeding Python’s decimal limit merely because the grid is very fine. Decimal input counts and other JSON integer fields must still fit the interpreter’s limits. Long auxiliary fractions on the command line can be printed as a ratio of hexadecimal integers. Its default log tolerance is 2⁻²⁰. Set `--bits` between 4 and 60 to specify an absolute log width of at most 2 to the negative of that number. Both commands accept `--assignment-only` for a fast layout check that omits all norm claims. The continuous checker stops with an error if a row needs more than 50,000 visited cells or exceeds its grid precision.

### Input

Use integers or rational strings for coordinates. Repeat a site by giving a positive integer count. This six-root example has three balanced packets.

```json
{"k":3,"sites":[[-1,1],["1/3","2/5",3],[0,2]]}
```

* `sites` accepts [real part, imaginary part, count] or [real root, count].
* `quadratics` instead uses [real part, squared imaginary height, count] or [real root, count]. For example `[1,2]` gives two real roots at one, whereas `[1,2,1]` gives one root of squared height two. The squared distance is (x−a)²+h. This format also represents exact non-square heights.
* `roots` lists [real part, imaginary part] once per occurrence.
* An optional `q` must equal the ceiling of n/k. The implementation does not handle extra degree slack, prescribed unequal sizes or per-site radius restrictions.

Each output row gives one packet. The entry in column i counts occurrences of site i, in input order. Column totals establish the polynomial identity, with any leading scalar assigned to one packet. Conjugating an occurrence preserves its squared modulus. The cost calculation is invariant under these scalings. Root isolation from coefficients is outside this implementation.

## Allocation

For a site a with squared height h let U = (1+|a|)²+h and let T = ((1−|a|)²+h)/U. The decay contribution is β = 4(1+|a|)/U. Let Y be the sum of β over all occurrences. An endpoint is unfavorable for a root if its distance there is strictly smaller. Ties have no vote.

1. For T below 1/4, split sites by unfavorable endpoint. Sort each list by increasing T. A prefix then consists of the largest losses at **any** clipping threshold. Traverse each sorted list cyclically through the packet labels. Every prefix fills the packets to within one occurrence.
2. With at least 3k regular occurrences, start both lists at packet zero. Then both unsigned profiles are nonincreasing in packet order. With fewer regular occurrences, start the second list at the label immediately following the first list. This leaves room for the remaining roots even with uneven target degrees.
3. For regular entries split by sign, assigning ties to one side. From a side of size s, form max(0, floor(s/k)−4) complete rows in decreasing β order. Inside each row oppose increasing vote to decreasing previous vote for that sign. The remaining slots are filled by decreasing β, choosing a least loaded packet with space. The reserve has fewer than 10k entries in total and at most 13 per packet.

The checker tests the cyclic prefixes by counting residue classes in each sorted run. The value −2 in the certificate denotes this default rule. The assignment uses no cutoff. The checker additionally reports a dyadic scale t as a diagnostic.

### Alternative rules

For `--adaptive`, try integers t from floor(log₂(Y/k)) down through 6. Set δ = 2⁻ᵗ and R = floor(Yδ−k). A nonnegative R suffices precisely when at least one endpoint has product of max(T,δ²) over its unfavorable occurrences at least $\delta^{2R}$. The first successful t is used. The diagnostic 0 means no scale passed. In that case the alternative uses the fixed cutoff k/Y for Y > 64k and cycles through the input for smaller Y. A value −1 identifies an explicitly requested fixed comparison.

For these clipped alternatives sort by increasing loss magnitude and give one entry of each row to every packet, opposing the accumulated order. Align the two resulting lists by decreasing total magnitude. If fewer than 3k regular occurrences are available or `--signed` is selected, use one signed list with placeholders instead. Pad only partial final rows.

All comparisons of accumulated logarithmic votes reduce to products of positive rationals. [cutoff.py](cutoff.py) uses directed squaring, exact equality detection by greatest common divisor cancellation, and precision doubling for unresolved inequalities. Entire identical rows can be dropped from the order comparison. For h input triples, the default returns a dense k by h table and uses a heap for the last vacancies. Its bit time is polynomial in the input length and in k, even with binary multiplicities. Only rows crossing a site boundary need explicit comparison products. The expanded-list comparison bound in the paper applies to an indexed representation. Materializing the table here also costs O(kh). The continuous checks and the optional comparison methods are separate.

The optional `--pivots` variant starts every regular entry at the same fractional share in a binary split. It preserves the count, two approximate vote totals and the exact β total by integer elimination on five columns. The log approximation uses a truncated series and downward fixed-point Horner steps within 1/n. It rounds at most four remaining fractions while preserving cardinality. This mode is included to compare methods.

## What the checker proves

[certify.py](certify.py) uses the original roots and the proposed matrix. It checks every integer entry, column total and balanced degree. For runs that select a dyadic cutoff it brackets the test with logarithm intervals, falling back to the exact product comparator at unresolved boundaries. The fixed variant skips that selection. In the small fallback of the noncyclic variants (Y ≤ 64k with no positive cutoff) the checker verifies sizes, identity and the requested norm enclosures, and omits the following profile tests. It checks occupancy differences, decay sums, the two unsigned profiles, their signed span and the finite Eₖ inequality where alignment applies. The comparison slack for votes is at most 1/1024 on the doubled log scale plus outward approximation error. Replaying the solver separately establishes the exact deterministic choice on the published inputs.

The effective count Z is enclosed by integer square roots. The command reports a sufficient H for the measured inequality ℒ ≤ H k log(2+Z/k), and Eₖ(kH). Here ℒ is the log cost of assigning every occurrence to its own packet. These diagnostics describe the hypotheses of the asymptotic theorem. The actual norm ratio is certified directly.

The interval checker [bounds.py](bounds.py) is independent of all allocation choices. For each cell use the larger of the squared midpoint distance and the squared halfwidth as the positive scale Hᵢ of a site. The weighted geometric mean of the scaled quadratics is bounded by their weighted arithmetic mean. That arithmetic mean is convex on the cell, so its maximum is attained at an endpoint. This yields a rational upper bound on the entire cell, even at roots. Lower witnesses are dyadic test points. Every interval is subdivided until its upper bound fits the claimed relative tolerance above the witness. A shared endpoint can settle an entire row at once.

The verifier rebuilds this cover without trusting any saved norm values. Repeated squaring carries an arbitrary power of two with outward-rounded integer mantissas. For a logarithm it reduces the mantissa to twice the inverse hyperbolic tangent of a number in [0,1/3]. Each downward power loses at most 9/8 fixed-point units. Four units per term plus one for the tail enclose the sum. The resulting log bounds are integers in units of $2^{-(\mathrm{bits}+6)}$. The optional amplitude interval is rounded outwards in millionths. For very large ratios only the log bounds are displayed.

## What the tests found

These are amplitude costs rounded for display. The [complete benchmark](benchmark.txt) gives outward intervals, including additional cases and comparison methods. It uses [a,b]eN for [a,b] times 10 to the power N. The H and Eₖ columns are independently rounded upward to millionths. The column t is the optional diagnostic cutoff. The columns `ordered`, `adaptive`, `fixed`, `signed`, `null`, `coordinate` and `published` refer respectively to the default cyclic loss order, the two clipped aligned alternatives, the single signed list, the earlier pivot variant, coordinate-order cycling and the saved polished assignments. The column `tail` counts leftover regular occurrences, `pivots` counts moves in the optional variant and `cells` counts visited verifier cells across distinct packet rows and the full product. The smaller number of roots favoring either endpoint is m. Only m ≤ k falls within the scarce-minority estimate.

| Example | Roots | k | Default | Fixed | Coordinate order |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reflected real pairs | 644 | 9 | 1 | 1 | 8.280 |
| Two left markers | 290 | 8 | 15.568 | 15.568 | 271,474 |
| 14 graded pairs | 1,000 | 8 | 43.125 | 39.850 | 26,652,830 |
| 18 graded pairs | 1,008 | 8 | 73.354 | 408.203 | 270,550,460 |
| Mixed real and complex | 1,024 | 8 | 20.483 | 14.322 | 98.617 |
| Shifted cloud | 131,072 | 2 | 89.841 | 89.841 | 89.841 |

The reflected example attains the exact optimum by keeping real pairs together. The signed rule exceeds 30 on this input. The two-marker instance deliberately places weak background sites in the cyclic positions of the markers. It is a stress test. The previously published polished allocations beat the default on both the mixed and cloud cases, with costs 1 and about 9.895 respectively.

The large inventory `huge` represents **24,000,000,000,071 roots** by fourteen triples. It has only five minority occurrences. Its successful t is 41, and H = 0.12 suffices. This gives E₂₄(24H) = 2.52. The measured cost still exceeds 4.35 × 10²⁶. A small exponent does not ensure a useful finite shot count.

For the Gaussian filter the [60-bit certificate](records/purity60.json) gives 928 ≤ 2⁶⁶ log K ≤ 930. The solution lies strictly above the known optimum one and within 1.3 × 10⁻¹⁷ of it. The study verifies a uniform bias allowance of 0.004386 for exp(−8.6371(x−1/4)²). For the specified two-slot ideal range estimator at additive error 1/40 and failure probability 1/20, both the default and the published optimum give 17,363 sufficient trials. This uses the upper bound 3.689 on log 40, using the saved amplitude upper bound in the fourth-power range estimate. These are sufficient budgets for one estimator. They impose no lower bound on quantum query or measurement complexity.

## Provenance

The `purity`, `cloud` and `mixed` inventories reproduce the published [purity, cloud and mixed1024 cases](https://github.com/nazeeh111/open-physics/tree/b53ab2c03c421d3f387a01065983f393c4e80ebb/problems/parallel-qsp/tradeoffs/factor/polish). [refs.json](refs.json) extracts the corresponding saved polished count tables. Their norms are recomputed here. The coordinate comparison deals sites sorted by real part and squared height, following [row_model.py](https://github.com/nazeeh111/open-physics/blob/b53ab2c03c421d3f387a01065983f393c4e80ebb/problems/parallel-qsp/tradeoffs/factor/row_model.py). The [filter and estimator derivations](https://github.com/nazeeh111/open-physics/blob/b53ab2c03c421d3f387a01065983f393c4e80ebb/problems/parallel-qsp/tradeoffs/factor/POLISH.md) and [earlier continuous chord method](https://github.com/nazeeh111/open-physics/blob/b53ab2c03c421d3f387a01065983f393c4e80ebb/problems/parallel-qsp/tradeoffs/factor/chord.py) give related background.
