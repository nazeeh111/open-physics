# One cyclic bound controls all groupings

This Lean 4 supplement proves a finite comparison for arbitrary real-valued fields on a common nonempty set of tests. Its input is a bound on each directed difference around a cycle. Its output is a simultaneous bound for every partition of the labels, even when each group has its own maximizing test. The proof also shows that the coefficient of the cyclic bound is best possible for real tables.

The analytical application supplies the fields, the cyclic inequality and two comparisons with polynomial norms. The Lean proof starts at those hypotheses. It makes no claim that its extremal tables arise from polynomial factors. It does not establish the circle argument, the existence of a suitable allocation of roots, or any asymptotic exponent.

## Convention and main statement

Use $n\ge1$ ordered labels, numbered from $0$ to $n-1$. Here $n$ counts labels, not polynomial degree. A field $F_i(x)$ is a real number at a test $x$. For every edge, including the closing edge, assume

$$
 F_i(x)-F_{(i+1)\bmod n}(x)\le M_i .
$$

Set $L=\sum_i M_i$. Some $M_i$ may be negative. Their sum is nonnegative on a nonempty test set because the directed differences telescope at each single test. The proof permits $L=0$.

A map $g$ to a finite set of group names encodes a partition. Write $A_b=\{i<n:g(i)=b\}$. Empty groups are allowed. For a subset of labels $A$ define

$$
 p(A)=\max_{1\le r\le n}
     \left(\frac{r|A|}{n}-|A\cap\{0,\ldots,r-1\}|\right).
$$

The last prefix has zero discrepancy. Using it in place of the empty prefix gives exactly the same maximum. The formal parameter $t$ in `Cycle.discrepancy` represents $r-1$.

Suppose $\sum_i F_i(x)\le H$ for every test. For **any** map $g$ and **any** choice of a test $x_b$ for each group, `Cycle.simultaneous` gives

$$
       \sum_b\sum_{i\in A_b} F_i(x_b)
             \le H+L\sum_b p(A_b).
$$

Thus the grouping and group-specific tests can be chosen after fixing a single array and a single set of edge bounds. There is no hypothesis that the same test maximizes every row. For arbitrary test types it suffices to use the pointwise hypotheses. For finite nonempty types `Cycle.price_of_grouping` takes the exact maxima of the individual differences, the grouped logs and the full log.

## Why the coefficients are barycentric

At test $x$ let $\lambda_t=M_t-F_t(x)+F_{(t+1)\bmod n}(x)$. These edge slacks are nonnegative and sum to $L$. Put $S_i=\sum_{t<i}M_t$ and $c_i=\overline S-S_i$, where an overbar denotes the arithmetic mean over the labels. The constants $c_i$ are independent of $x$ and sum to zero. The telescoping calculation proved in `Cycle.centered_identity` is

$$
 F_i(x)-\overline F(x)-c_i
     =\sum_{t<n}\lambda_t
          \left(\frac{t+1}{n}-\mathbf1_{i\le t}\right).
$$

Each parenthesized vector is a vertex of the negative prefix simplex. For $L>0$ divide the slacks by $L$. At zero total, all slacks vanish and one may use probability one at a single vertex before multiplication by zero. `Cycle.cycle_iff_simplex` proves both directions at the **same total** $L$. The reverse proof uses the fact that each vertex increases along every edge except possibly the closing one, where its drop is at most one. `Cycle.cost_minimal` shows that for a finite table the sum of the directed maxima is the smallest possible scale.

For any linear contrast $u$ with $\sum_i u_i=0$, `Cycle.linear_bound` proves the bound by $L$ times the largest negative prefix sum of $u$. Every contrast uses the same offsets. For groups, the prefix sums become $p(A_b)$ and the constant offsets cancel across the partition.

## From logs to products

Let $R>0$ and suppose the total smoothed log satisfies $\sum_i F_i(x)\le\log R+E$ at every test. Suppose each $y_b\ge0$ is at most $\exp(\sum_{i\in A_b}F_i(x_b))$ at some test for its group. Then `Cycle.product_bound` proves

$$
       \frac{\prod_b y_b}{R}\le
                   \exp\!\left(E+L\sum_b p(A_b)\right).
$$

The proof allows zero values of $y_b$ and never takes their logarithms. For the interval application $R$ is the full norm, $E=1$, and $y_b$ is a grouped factor norm. The assumptions about those norms and the smoothing are the analytical inputs.

## Every divisor, with the same ordering

For $d\mid n$ and $d>0$, group by label modulo $d$. The group with residue $j\in\{0,\ldots,d-1\}$ has price $j/d$. On a prefix of length $r$ it has $\lfloor r/d\rfloor+\mathbf1_{j<r\bmod d}$ members. This gives the upper bound on its price and a maximizing prefix. The sum of the $d$ prices is $(d-1)/2$. `Cycle.divisor_bound` applies this conclusion to one finite test table for every divisor.

If the original label sizes are $q$ with an extra unit on the first $p\le n$ labels, the grouped sizes are

$$
      \frac nd q+\lfloor p/d\rfloor+\mathbf1_{j<p\bmod d}.
$$

`Cycle.grouped_quota` and `Cycle.grouped_balance` prove this calculation and the difference-at-most-one property for any $q$, including zero.

## Repeated letters and changes of the starting position

The same finite argument applies to a word of period $n$. The positions in the word are the primitive labels. The group name $g(i)$ is the letter in position $i$. A letter may appear repeatedly. For a letter $b$, let $m_b(r)$ be its number of occurrences in the first $r$ positions of the periodically extended word. Its delay is

$$
       a_b=\max_{0\le r<n}\left(\frac{r|A_b|}{n}-m_b(r)\right).
$$

`Cycle.delay_eq_price` proves $a_b=p(A_b)$, including the switch between the empty prefix and the full one. `Cycle.word_bound` then bounds the sum of grouped maxima minus the full maximum by $L\sum_b a_b$. The same fields work for every word of this period. `Cycle.word_quota` proves that initial sizes $q$ with an extra unit in the first $p\le n$ positions give exactly $m_b(nq+p)$ entries to each letter. In this generality two letter counts can differ by more than one.

Changing the starting position by $s$ subtracts the prefix deficit at $s$ from every delay, separately for each letter. The sum of these subtracted quantities is zero. `Cycle.rotation_invariant` proves that the total delay is unchanged under every cyclic shift, even when the shift exceeds the period. A shift can change the individual target counts.

## A sharp table and a numerical check

Use all prefix vertices as columns of one real table. At test $t$ the value of label $i$ is $(t+1)/n-\mathbf1_{i\le t}$. For $n\ge2$ the cyclic cost is one and the full maximum is zero. The maximum on *each* subset equals its price. `Cycle.all_tight` proves equality for every partition of this same table. Consequently no smaller coefficient works in the finite comparison without additional hypotheses on the fields.

For six labels the Lean tests compute the following values.

| Quantity | Value |
|---|---:|
| $F_0(1)$ | $-2/3$ |
| Maximum of the first directed difference | $0$ |
| Maximum of the closing directed difference | $1$ |
| Sum of the two group maxima modulo two | $1/2$ |
| Sum of the three group maxima modulo three | $1$ |
| Sizes after grouping $4,4,4,4,4,3$ modulo two | $12,11$ |
| Sizes after grouping the same list modulo three | $8,8,7$ |

The arithmetic test and the general equality statement use the same definitions. An independent acceptance module rewrites the mathematical result in terms of sums and maxima. It also proves that the two-label model admits no representation of scale zero. That table has columns $(-1/2,1/2)$ and $(0,0)$. Its first directed maximum is zero, while the closing edge has maximum one. Dropping that edge would incorrectly bound the separate maxima by their combined maximum.

## Files

| File | Main declarations |
|---|---|
| `CycleCore.lean` | `contrast_sum`, `slack_total`, `centered_identity` |
| `CycleSimplex.lean` | `normalize`, `caps_simplex`, `simplex_caps`, `cycle_iff_simplex` |
| `CycleLinear.lean` | `linear_bound` |
| `CycleGrouping.lean` | `common_offsets`, `simultaneous`, `majorized` |
| `CycleFinite.lean` | `cost_minimal`, `price_of_grouping` |
| `CycleProduct.lean` | `product_bound` |
| `CycleResidues.lean` | `residue_price`, `all_residue_prices`, `grouped_balance`, `divisor_bound` |
| `CycleWord.lean` | `word_quota`, `word_bound`, `rotation_invariant` |
| `CycleSharp.lean` | `model_cost`, `model_peak`, `all_tight` |
| `CycleTests.lean` | Six-label equalities and grouped degrees |
| `Acceptance.lean` | Restated theorem types and a zero-scale counterexample |
| `AxiomChecks.lean` | One dependency query for each of 116 named definitions and theorems |

## Replay

The project uses Lean 4.19.0 and mathlib v4.19.0. The included Lake manifest pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records the transitive package revisions. With a prepared toolchain and its corresponding compiled mathlib on `PATH` and `LEAN_PATH`, run the following in this directory.

~~~sh
python3 -BSO audit.py
~~~

With a standard Lake installation, the equivalent sequence is

~~~sh
lake exe cache get
lake env python3 -BSO audit.py
~~~

The Python script uses only the standard library. It checks the toolchain, the mathlib revision recorded in the manifest and every local source file. It rebuilds the Lean modules in a fresh directory with warnings promoted to errors, including the independent acceptance statements. It checks that every named declaration has one `#print axioms` report, matches the exact transitive dependencies in `dependencies.json`, and permits only `propext`, `Classical.choice` and `Quot.sound`. It then compiles a deliberately altered claim that the three-group sum is two. Success requires Lean to reject that claim with the expected type mismatch against the proved value one.

The audit trusts the installed compiler and the imported library objects on the supplied path. It does not rebuild mathlib or attest the provenance of external binaries. It checks the proof sources in this package against the specified environment.
