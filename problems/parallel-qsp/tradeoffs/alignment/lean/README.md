# Endpoint alignment in Lean 4

This companion proves the sharp finite inequality for two ordered lists of endpoint loads. It also proves the signed row estimates, stability under rounding, the degree count for the marker construction and pointwise decay for any finite list of complex roots on the unit interval.

The formal results stop before the integral estimate on the full norm. They do not verify the entire allocation algorithm, its bit complexity, the analytic lower examples or the final minimax theorem for polynomials.

## The ordered-list theorem

Fix a positive integer $k$ and a real budget $S\ge0$. For two nonnegative nonincreasing lists $p,q$ of length $k$, each of range at most one, write

$$
 s=\min\left(\sum_i p_i,\sum_i q_i\right),\qquad
 D=s-\sum_i\min(p_i,q_i).
$$

Among all such pairs with $s\le S$, the exact maximum of $D$ is

$$
 E_k(S)=\max_{j=0,\ldots,\lfloor k/2\rfloor}
                 \min(j,S)(1-j/k).
$$

The theorem `Acceptance.ordered_optimum` states this directly as a greatest element, including attainment. The functions representing lists use indices $0,\ldots,k-1$. Their values beyond the first $k$ places are irrelevant. Both unequal sums and width one are allowed. Common order matters. The two lists $(1,0),(0,1)$ have loss one at width two, twice the ordered upper bound.

For $r=\lfloor S\rfloor<\lfloor k/2\rfloor$, only two grid positions are needed,

$$
 E_k(S)=\max\{r(1-r/k),\ S(1-(r+1)/k)\}.
$$

The coefficient is nondecreasing in both $k$ and $S$, is 1-Lipschitz in $S$, and reaches $\lfloor k^2/4\rfloor/k$ at $S=\lfloor k/2\rfloor$. At an integer budget $m$ it equals $j(1-j/k)$ for $j=\min(m,\lfloor k/2\rfloor)$.

### A direct finite proof

1. Reduce the larger total to $s$ by scaling its list down. This can only decrease the overlap. With equal totals the loss is the sum of the positive differences. Fix the indices of those differences to make the objective linear in each list.
2. The successive drops of a nonincreasing list $f$ of total $s$ are nonnegative and sum to at most one. Put the remaining mass at index zero. These weights have mean $s-k f_{k-1}\le s$. With the same weights, $f$ is the mean of the shifted prefixes
   $$
     A_j(i)=\mathbf1_{i<j}+(s-j)/k.
   $$
   A prefix with $j>s$ can have negative entries. The next step accounts for this.
3. Suppose a linear test takes value $L_j$ on $A_j$. An upper bound $C$ on all low prefixes $j\le s$ and on each two-prefix blend with mean index $s$ implies the same bound on $f$. Indeed take the largest of zero and $(L_j-C)/(j-s)$ for high indices. Calling it $u$, every index satisfies $L_j\le C+u(j-s)$. For low indices this is exactly the constraint from the blend with a maximizing high index. Averaging works because $u\ge0$. This gives an explicit finite certificate without needing a polytope extremum theorem.
4. Each two-prefix blend is one on an initial interval, constant at a height in $[0,1]$ on a second interval, and then zero. Comparing any two canonical lists reduces to an interval of positive differences or its complement. `Scalar.lean` proves the key bound for $0\le t\le s\le d+t\le k$ and positive integer $d$,
   $$
   d\left(\frac{s}{d+t}-\frac{s-t}{k}\right)\le E_k(s).
   $$
   Here $t$ is an integer. The proof factors polynomial differences after clearing positive denominators.
5. Apply the certificate once to each side of the fixed linear objective. The upper bound follows. For equality choose a maximizing prefix length $j$. Keep one list constant at $S/k$. If $S\ge j$, give the other list a unit prefix of length $j$ plus the uniform residual $(S-j)/k$. Otherwise put $S/j$ on that prefix and zero elsewhere.

At width five and budget $3/2$, the lists $(3/4,3/4,0,0,0)$ and $(3/10,3/10,3/10,3/10,3/10)$ realize $9/10$. The lower grid point alone gives $4/5$. The witness module checks the crossover at $S=4/3$ and the capped value $6/5$.

## The pointwise product estimate

For a normalized variable $x\in[0,1]$, a root $a_i+\mathrm i b_i$ and any $T\ge1$, put

$$
 A_i=a_i^2+b_i^2,\quad B_i=(1-a_i)^2+b_i^2,\quad
 M_i=\max(A_i,B_i),\quad t_i=\sqrt{\min(A_i,B_i)/M_i}.
$$

Here $M_i$ is the **squared** endpoint scale. Define $g_i(x)=\sqrt{((x-a_i)^2+b_i^2)/M_i}$ and $w_i=-\log\max(t_i,e^{-T})$. Sum $w_i$ at the nearer endpoint of each root. A tie has weight zero. Write $V$ for the smaller of the two endpoint totals, $Y=\sum_i(1-t_i^2+1/M_i)$ and $r=\min(x,1-x)$. The formal inequality is

$$
  \prod_i g_i(x)\le
    \exp\left(-Yr/4-
       V\max\left(0,1-\frac{2\log(1+r e^T)}T\right)\right).
$$

`Alignment.pointwise` proves this for all real and imaginary coordinates. `Acceptance.endpoint_product` restates it in Cartesian form with the manuscript's $T\ge4$. The product form remains valid when a factor vanishes. The proof first verifies the interpolation chord from two exponential tangents, then uses the squared-distance identity in each orientation. The only logarithms taken of actual test factors in the proof occur after checking strict positivity.

## Where to read the results

The short names in the table are in the namespace `Alignment`.

| File | Main declarations |
|---|---|
| `Envelope.lean` | `E_half`, `E_floor`, `E_quarter`, `E_width`, `E_lipschitz` |
| `Scalar.lean` | `interval_grid` |
| `Profiles.lean` and `Vertices.lean` | `Ordered`, `Canonical`, `canonical_bound` |
| `Drops.lean` | `drops_repr`, `affine_majorant`, `canonical_support` |
| `Aligned.lean` and `Attainment.lean` | `aligned`, `attained`, `witness_gain` |
| `Transfer.lean` | `optimum`, `scaled`, `transfer`, `roundoff` |
| `Votes.lean` | `opposite_rows`, `common_sign`, `signed_budget`, `integer_budget` |
| `Markers.lean` | `marker_index`, `degree_count`, `marker_gain` |
| `Chord.lean` and `Pressure.lean` | `chord`, `root_decay`, `finite_decay` |
| `Distances.lean` | `edge_slope`, `tie_clip`, `pointwise` |

`transfer` accepts per-packet lower errors, a total discrepancy and a budget error. The conclusion keeps these errors separate. `opposite_rows` assumes a row was placed opposite to the current packet order. `marker_gain` assumes the per-root gain and the balanced degree data. Neither theorem certifies an implementation.

## A packet retaining the initial loss

Write $n$ for the degree, $2\le k\le n$ for the number of packets and $q=\lfloor n/k\rfloor$. The normalized distance to a Cartesian root $(a_i,b_i)$ is

$$
 g_i(x)=\sqrt{\frac{(x-a_i)^2+b_i^2}{\max(a_i^2+b_i^2,(1-a_i)^2+b_i^2)}} .
$$

Suppose $0\le L\le A$ and $\prod_i g_i(x)\le e^{-L}$ on $[0,1]$. The theorem `Acceptance.first_packet` gives one subset $S$ of exactly $q$ occurrences such that, for every $x$ on that interval,

$$
 e^L\prod_{i\in S}g_i(x)\le
 \exp\left((1-1/k)A + 177(1+A/k)\frac{A}{kq}\right).
$$

The statement allows repeated or singular roots. One can use the actual initial loss for $L$. Each remaining normalized factor is at most one everywhere. The theorem concerns the protected packet itself. It does not formalize the final passage to the supremum over all polynomials or an implementation's runtime.

The main intermediate theorem `Acceptance.simultaneous_smooth` is independent of roots. Given any finite list of real polynomials $P_i$ of degree at most two and any allowed target size $p$, one subset $F$ of size $p$ satisfies

$$
 \frac{p}{|I|}\sum_{i\in I}f(P_i(x))\le \sum_{i\in F}f(P_i(x))+14M,
 \qquad f(y)=-\frac12\log(1-y),
$$

simultaneously at every $x$ and every $M\ge0$ where all the inputs $P_i(x)$ lie in $[0,\min(M,3/4)]$. For the empty input the target is zero and Lean uses $0/0=0$. The more general `Alignment.Vanish.smooth_round` takes arbitrary initial weights between zero and one with integral total.

The following list describes how the proof obtains one choice for all tests.

1. `MomentRounding.lean` places the $2t+1$ coefficients of power $t$ in slots $t^2$ through $(t+1)^2-1$. Order zero enforces the count. When there are too many fractional entries, finite-dimensional linear dependence supplies a direction preserving every active slot. The first boundary contact fixes another occurrence permanently. Discarding only the highest order at each stage leaves at most $(t+1)^2$ entries that can change after order $t$ is dropped.
2. `LogBudget.lean` and `SmallLoss.lean` convert the resulting moment errors into a simultaneous logarithm bound. An elementary telescoping majorant after the first three terms gives $1663/128<13$ for the charge sum when at least three terms are kept. A separate geometric estimate bounds the tail by $M$.
3. `Reserves.lean` constructs the eight-cell reserve and the union of three coefficient reserves. Each coefficient sum dominates 56 times the coefficient of every remaining occurrence, even when the reserves overlap. In `Packet.lean` the remaining deficit bound can be taken as the total reserved loss divided by 28. Its error of 14 times that bound fits within the uncharged half of the reserve. A finite cap at zero avoids subtracting infinite losses.
4. `FixedCap.lean` verifies the normalized Cartesian identities and the Lipschitz estimate. Taking $B=\lceil4A/k\rceil$ works because $\log(4/3)\ge1/4$. The bound $8B+169\le177(1+A/k)$ gives the displayed constant. `PacketChecks.lean` states the raw interfaces and includes exact witnesses. `Alignment.Vanish.equal_degree_correction` checks the algebraic identity for the lower correction without making a lower-example existence claim.

## Reproduce the audit

The project pins Lean 4.19.0 at revision `6caaee842e9495688c1567e78c0e68dbb96942aa` and mathlib v4.19.0 at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Use Python 3.9 or later. With the matching compiler on `PATH` and its precompiled dependencies on `LEAN_PATH`, run from this directory

~~~sh
python3 -BSO audit.py
python3 -BSO check_alignment.py
python3 -BSO check_packet.py
~~~

In a standard Lake workspace the corresponding setup and proof commands are

~~~sh
lake exe cache get
lake env python3 -BSO audit.py
~~~

All three Python scripts use the standard library. The audit copies sources to a fresh local directory, compiles all 23 modules with warnings treated as errors, checks transitive imports and compares individual kernel dependency reports for all 264 explicit declarations to `dependencies.json`. The only permitted foundations are `propext`, `Classical.choice` and `Quot.sound`. The expected final type error comes from an isolated negative test replacing $9/10$ by $4/5$. The audit requires rejection of that equality before reporting success. The compiler and compiled mathlib objects are trusted inputs. The script checks the project pins and does not rebuild external libraries.

The separate arithmetic checker evaluates the raw loss on ordered lists, enumerates extreme pairs at the transition budgets, checks perturbations, opposite rows and marker counts, and exercises the Cartesian formula at high precision with singular and very remote roots. The decimal tests are numerical diagnostics. The all-width and all-coordinate results are proved in Lean.

The packet checker separately exercises coefficient-preserving moves, locked entries, exact-cardinality selections on weighted repeated sites, coefficient reserves, power errors and the fraction identity. The logarithmic and product probes in that script use floating point. They supplement the universal statements in the Lean files.
