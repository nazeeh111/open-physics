# A single quota and a reversed pair of probes

This Lean 4 supplement verifies the finite comparison behind a balanced two-class certificate. Once the group is oriented, the lower bound on one class also holds on the other class after reversing the same two probes. Zeros are allowed throughout. No division by a probe value is needed.

## What the comparison says

There are $n$ labelled occurrences, each with two nonnegative probe values $l_i,r_i$. Repeated values have separate labels. Fix $H$ at least as large as both full products. For a subset $S$ put

$$
 U(S)=\prod_{i\in S}l_i\prod_{i\notin S}r_i,\qquad
 V(S)=U(S^c).
$$

For rows of size $m$, choose a group $G$ and threshold $d$. The low class has $|S\cap G|\le d$, and the high class has $|S\cap G|>d$. These terms describe the count in $G$.

Suppose $n=2m$ or $2m+1$, $m\ge1$, $|G|=2j-1$ and $d=j-1$. If $U\ge p>H$ on every low row, then **$V\ge p$ on every high row**. The theorem `Quota.Probes.balanced_transfer` expresses $|G|=2j-1$ as $|G|+1=2j$. It uses `P.swap.High` for the reverse orientation.

The stronger `transfer_at_boundary` only needs $n\ge2m$, $|G|\le 2d+1$, $m>0$ and $p\ge\prod_i r_i$. In particular this includes equality at the all-right product. Here is the argument. For any high row $S$, the set $T=S^c$ has at least $m$ elements and meets the quota. Every size-$m$ subset of $T$ is low. Call a label decreasing if $l_i<r_i$.

* If $T$ has fewer than $m$ decreasing labels, include all of them in a size-$m$ subset $A$ of $T$. Adding the remaining labels can only increase the product. Thus $p\le U(A)\le U(T)=V(S)$.
* Otherwise take $A$ entirely from the decreasing labels. If $U(A)\le U(T)$ we are done. In the remaining case, $U(A)>U(T)\ge0$, so every factor in $U(A)$ is positive. Replacing its $m$ selected values by the strictly larger right values gives $U(A)<\prod_i r_i\le p$, a contradiction.

This proof is `compress_sharp` followed by the quota comparison. The weaker `compress` includes $m=0$ and gives $U(A)\le\max(\prod_i r_i,U(T))$.

## How much the reverse price improves at odd degree

Suppose $n=2m+1$, $|G|\le 2d+1$, and every low row has price at least $p\ge0$. For a high row $S$, its complement $T$ has $m+1$ labels and at most $d$ group members. Omitting each label in turn gives $m+1$ low rows. Multiplying their prices gives

$$
 p^{m+1}\le\prod_{i\in T}U(T\setminus\{i\})
           = V(S)^m\prod_i r_i .
$$

Each selected left value appears $m$ times. A right value in $T$ appears once and a right value outside $T$ appears $m+1$ times. The identity uses no cancellation. The declarations `Quota.omission_product`, `Quota.Probes.omission_identity` and `Quota.Probes.odd_power_right` prove these steps.

For $p>H$, `odd_power` gives $p^{m+1}\le V(S)^m H$. The theorem `odd_strict_transfer` proves both $V(S)>p$ and $\prod_i r_i>0$. In particular $H>0$ whenever there is such a high row. For $m\ge1$ the power inequality is equivalent to the article’s $V(S)\ge p(p/H)^{1/m}$.

## Why a strict certificate has this form

Start with any two probe pairs, possibly unrelated, satisfying the same full-product bound $H$. Suppose the first forward value on every low row and the second forward value on every high row are at least a common $p>H$. For $n\ge2m$, `sizes` proves

$$
 d<m,\qquad 2d+1\le |G|\le n-2m+2d+1.
$$

One pair cannot give a strict bound on every row, by compression with $T$ the whole inventory. If $|G|\le2d$, take a row containing $\min(d,|G|)$ members of $G$. Its complement also meets the quota, so compression gives both $U>H$ and $V>H$ on that row. This contradicts $UV=(\prod l_i)(\prod r_i)\le H^2$. Apply the lower size bound to the group $G^c$ and threshold $m-d-1$ to obtain the upper bound.

At balanced sizes either $|G|=2d+1$ or the complemented group has size $2(m-d-1)+1$. In the latter case the classes exchange roles. The theorem `normal_form` preserves the certified lower bound while using one probe pair and its reverse. For every $i\in G$ and $j\notin G$ in this orientation, `strict_prefix` proves

$$
                         l_i r_j < l_j r_i.
$$

Indeed, exchanging $i$ for $j$ in a row at the boundary moves it from the high class to the low class. The forward price strictly increases. Factoring out the common nonnegative product proves the strict comparison.

## Which sorted row gives the best guarantee?

Suppose the supplied order satisfies $l_i r_j\le l_j r_i$ for every $i\le j$. This agrees with sorting by $l_i/r_i$ when all right values are positive. The cross-product condition also makes sense at zero. Let $n\ge2m$ and $0\le d<m$. Use the first $2d+1$ labels as the group. In one-based notation the candidate row is

$$
 T=\{1,\ldots,d\}\cup\{2d+2,\ldots,m+d+1\}.
$$

The Lean definition `Quota.prefixRow` uses zero-based positions in `Fin n`. Theorem `prefix_optimum` proves that this row minimizes the forward price on the low class and that every competing group of size $2d+1$ admits a low row of price at most $U(T)$. The proof works with ties and requires no strict lower bound. The comparison with competing groups uses only the first $m+d+1$ positions. They contain at least $m-d$ outsiders of any such group. Keep that many outsiders and the first $d$ positions, then fill any remaining slots within this prefix. Relative to $T$, every new position precedes every removed position.

For a target $p>H$, `prefix_certificate` proves an equivalence. Some group of that size and some second pair can certify $p$ at this cap and the given first pair exactly when $p\le U(T)$. The reverse implication uses the prefix group and the swapped pair. The formal statement assumes the cross-product order. It does not find the order or optimize the probes.

## Which minimum is certified

Define $E(S)=\max(H,U(S),V(S))$. In the oriented form, a minimizer of $U$ over low rows must use exactly $d$ group members. Otherwise exchanging a selected outsider for an unselected group member strictly improves the positive product. This is `quota_tight`. The theorem `boundary_minimum` constructs a common minimizing row for the low forward price and $E$ on all rows. The theorem `balanced_minimum` starts from two arbitrary probe pairs and identifies which of the two count boundaries contains the witness for the selected pair.

For actual factor norms $M(S)$, the implication $p\le M(S)M(S^c)$ holds if each norm dominates both evaluations. This is `factor_lower`. If $H=M([n])$ and every norm equals the larger of its two evaluations, `endpoint_eq` identifies $E(S)$ with the product of the two separate maxima. Establishing those analytic hypotheses for particular polynomials, sorting the labels, implementing a search and estimating quantum resources are outside this formal proof.

## Replay

Use Lean and mathlib 4.19.0, Python 3.9 or later and no additional Python packages. With elan managing Lean, run in this directory

~~~sh
lake update
lake exe cache get
lake env python3 -B audit.py
~~~

With the pinned tools and compiled mathlib already on `PATH` and `LEAN_PATH`, run `python3 -B audit.py` directly. It recompiles every listed local module in a fresh directory with warnings promoted to errors. The audit matches 81 explicit declarations against their dependency reports and allows only `propext`, `Classical.choice` and `Quot.sound`. It also requires rejection of a deliberately false price.

| Source | Coverage |
|---|---|
| `QuotaCore.lean` | Products, compression and transfer |
| `QuotaNormal.lean` | Group sizes and reduction to one pair |
| `QuotaOdd.lean` | Single omissions, the power inequality and strict improvement |
| `QuotaExchange.lean` | Exchange and strict separation |
| `QuotaPrefix.lean` | Optimal ordered group, explicit attaining row and strict certificate test |
| `QuotaMinimum.lean` | Boundary minimizers and comparison with separate norms |
| `QuotaTests.lean` | Exact even, odd and failure examples |
| `AxiomChecks.lean` | Dependency reports for the preceding sources |

In the tests, the marked label has $l=0$, the other left values equal two, and all right values equal one. Take the marked singleton as $G$, $d=0$ and $m=2$. For both four and five labels every low value is four. With five labels the reversed value on the high row $\{0,1\}$ is eight, and the least endpoint cost is four. Here `odd_power_all` applies the quantitative comparison to every high row. The example `odd_power_tight` attains equality $4^3=8^2\cdot1$ even though the forward value on $\{0,1\}$ is zero. Swapping the probes makes the full right product vanish. The example `odd_zero_right` verifies the nonnegative form at $p=0$ in this case. The negative control tries to replace the proven reverse value eight with nine. Finally, taking all left values equal to $1/2$ on five labels gives $U=1/4$ and $V=1/8$ on every two-element row. A price below the all-right product thus need not transfer.

The seven-label example has three left values $1/3$, four left values $2$ and all right values $1$. For $m=3$ and cap one the attaining row is $\{0,3,4\}$ in Lean. Its price is $4/3$. The theorem `seven_threshold` checks this exact cutoff against all three-member groups and all auxiliary probes at a strict target.
