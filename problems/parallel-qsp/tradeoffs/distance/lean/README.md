# A sorting formula for normalized complex root products

A slot holds the occurrences assigned to one factor. Its cap is the maximum number it may receive. Write $r$ for the number of markers, $n-r$ for the number of ordinary roots and $s=n/r\ge6$. Normalize each linear factor as $(x-z)/(1-z)$. A marker lies within $1/(8s)$ of $-1$. Ordinary roots satisfy
\[
 0\le\Re z\le\tfrac12,\qquad |\Im z|\le1,\qquad
 \beta_z=\frac{|-1-z|}{|1-z|}\le B=s^{1/(s-1)}.
\]
The geometry implies $\beta_z\ge1$. List ordinary roots in increasing order of $\beta_z$, and caps $c_j$ in decreasing order. Equal weights and repeated roots are allowed.

The proof in Lean establishes the **attained** minimum of the product of slot norms divided by the full product norm. All norms take the supremum over the real interval $[-1,1]$. The full product has norm one. For caps at most $\lceil s\rceil$ whose sum is at least $n$, the minimum is
\[
  \prod_{i=1}^d\beta_i,\qquad d=\max\left(0,n-\sum_{j=1}^{r}c_j\right).
\]
A missing cap contributes zero. This includes exact prescribed degrees summing to $n$. For a common cap $Q$, any $k\ge r$ and $kQ\ge n$, the same rule gives $d=\max(0,n-rQ)$ with no restriction on the size of $Q$. For $\beta_i>1$ the least feasible common cap giving unit cost is $\lceil s\rceil$.

## Why sorting works

Every unmarked slot attains its norm at $-1$, where it pays its full product of weights. A slot with a marker and at most $\lceil s\rceil$ roots has unit norm. At most $r$ slots have markers. Even if these are the largest slots, at least $d$ ordinary roots remain uncovered. Every sublist of at least $d$ weights costs at least the product of the first $d$.

The formal allocation proof works from the largest slot down. When markers remain, take one or as many as necessary to keep all remaining markers within the remaining capacity, whichever is larger. Fill the rest of that slot from the high end of the ordinary list. When markers run out, use the remaining ordinary list in order. The proof keeps the identities of the occurrences and certifies both multisets by permutation. If a common cap exceeds $\lceil s\rceil$, construct the unit-cost allocation with that smaller cap first.

## Formal map

All declarations are in the `Ordinary` namespace.

| File | Principal declarations | Content |
|---|---|---|
| Assignment.lean | mass_subperm, slot_bound, sorting_lower, allocate, allocation_minimum | Every feasible assignment is covered. The minimizing prefix can actually be realized. |
| Profile.lean | marked_peak, unmarked_peak, row_cost, sorted_minimum | Turn pointwise estimates into continuous supremum norms and an attained optimum. |
| Slack.lean | height_ge_one, cost_lower, prescribed_minimum, common_minimum | Exact degrees, oversized common caps and a lower bound for arbitrary caps. |
| Endpoints.lean | tangent_bound, left_decay, B_le, limit_estimate, many_limit | Pointwise inequalities, including the nonintegral mean degree and possible real zeros. |
| Sorting.lean | norm_one, common_cost, sorted_cost, prescribed_cost, product_identity | Actual complex linear factors, their interval suprema and an identity at every real argument. |
| Calibration.lean | calibrate, rational_curve | Each fixed imaginary coordinate and admissible weight yield a unique real coordinate. The rational parametrization uses the prescribed squared height. |
| Consequences.lean | unit_threshold, uniform_cost, saturated_lower | Exact unit threshold, equal-weight value and the saturated power bound for any $0<r\le k/2$. |
| Acceptance.lean | check_common, check_unequal, check_calibration, check_order | Separate statement checks with expanded norms and a strictly ordered allocation example. |

### A short route to the left endpoint estimate

Let $a=\Re z$, $b=\Im z$ and $0\le y\le1$. The squared modulus relative to $-1$ is
\[
 \frac{(1+a-y)^2+b^2}{(1+a)^2+b^2}.
\]
For $0\le y\le2/3$ the quotient is at most $1-2y/3$. For $2/3\le y\le1$ it is at most $5/6-y/3$. Both comparisons reduce to polynomial inequalities after multiplying by the positive denominator. The first line is the tangent to $e^{-2y/3}$ at zero. The second line lies below its tangent at one because $e^{-2/3}\ge1/2$. Taking square roots yields the required decay without differentiating a log distance.

For a marked group write $m$ for its marker count and $\ell$ for the other count. The single marker estimate at exponent $s$ and the individual marker bound imply unit norm whenever $\ell\le ms$. This includes the full list and every marked slot of size at most $\lceil s\rceil$. The formal proof never partitions an integer list into fractional groups.

## Replay

Use Lean 4.19.0, Mathlib v4.19.0 at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` and Python 3.10 or later. No other project modules are needed. The script uses the Python standard library. Point it at any Lake project with that Lean toolchain and Mathlib revision and an installed Mathlib cache. For example, from this proof directory, in a shell with Elan and Lake available, run

~~~sh
proof="$PWD"
project=$(mktemp -d)
cp lean-toolchain lakefile.toml "$project/"
(cd "$project" && lake update && lake exe cache get)
python3 -BSOu "$proof/audit.py" "$project" --listing
~~~

If the corresponding Lean executable and package search paths are already available, use `--ambient`. The verifier checks the toolchain label and the Mathlib revision in the Lake manifest. It trusts the installed Lean executable and Mathlib objects. It makes a temporary copy of every local source, compiles in dependency order with warnings as errors, checks source digests and uses `#print axioms` on all explicit theorem, definition and structure declarations. The permitted built-in dependencies are `propext`, `Classical.choice` and `Quot.sound`. The negative check asks Lean to accept a nearby wrong answer. For capacities $(3,2,1)$, one marker and weights $(2,3,5,7,11)$ the answer is $2\cdot3\cdot5=30$. The verifier requires 31 to fail at that statement.

## Scope

The formal minimization ranges over all assignments of the two root lists to slots, including repetitions, empty slots and degree slack. The factors are explicit normalized complex products. Conversion of a separately specified arbitrary complex polynomial factorization to occurrence lists by unique factorization, and the reduction from a nonnegative response to complex linear factors, remain mathematical steps outside these files. The results concern costs of exact root assignments. No quantum circuit, statistical estimator, complexity lower bound for other methods or implementation of a numerical solver is verified here.
