# Factor, check and budget a parallel QSP response

Run the commands here from this directory. The examples use CPython 3.12. All certificate readers, interval tests and the default replay use the standard library. NumPy proposes roots, assignments, gates and simulated counts. SciPy is used only for the higher-degree optimization search. A numerical proposal has no authority over the verifier.

## Start with a complete example

The input [edge-2-4](../results/edge-2-4/input.json) specifies the norm-one polynomial $((1+x)/2)^2((5x-1)/4)^{14}$ and two degree-four amplitude slots. Check the saved solution without installing packages.

~~~sh
src=../results/edge-2-4
python3 -BSO check.py "$src/input.json" "$src/exact.json"
python3 -BSO walk_check.py "$src/input.json" "$src/exact.json" "$src/exact.walk.json"
out=$(mktemp -d)
python3 -BSO menus.py --export edge-2-4 --output "$out/selected.json"
python3 -BSO plan_check.py "$src/input.json" "$out/selected.json" --histogram ../planning/histogram.json
~~~

The optimal exact squared scale is $25.62890625$. The plan selects the all-outcome program for its default error and failure budget. The histogram is a simulated record tied to a program fingerprint. The readout certifies the arithmetic and the stated statistical procedure under the assumed sampling law.

For generation, install [requirements.txt](requirements.txt) in a fresh Python 3.12 environment. Use a **different** environment for [requirements-cover.txt](requirements-cover.txt) when generating the higher-degree grid. The versions record the two environments used. A different platform, math library or solver can choose another partition or consume a different search budget. Check each regenerated certificate.

~~~sh
src=../results/edge-2-4
out=$(mktemp -d)
python3 -BO run.py "$src/input.json" "$out/exact.json" --exhaustive
python3 -BSO check.py "$src/input.json" "$out/exact.json"
python3 -BO walk.py "$src/input.json" "$out/exact.json" "$out/gates.json"
python3 -BSO walk_check.py "$src/input.json" "$out/exact.json" "$out/gates.json"
python3 -BO plan.py "$src/input.json" "$out/plan.json" --method exact
python3 -BO plan.py "$src/input.json" "$out/plan.json" --resume --method effects
python3 -BSO plan_check.py "$src/input.json" "$out/plan.json" --expect exact --expect effects
~~~

Use a separate output for each attempt. The planner writes a verified candidate before advancing to the next one and rechecks saved candidates on `--resume`. It ranks the full saved menu by sufficient shots. If no candidate meets the error budget it returns a failure. A global optimum over instruments is outside this ranking.

## Inputs and units

A complete input for $T_6^2=(1+T_{12})/2$ is

~~~json
{"k":3,"q":2,"basis":"chebyshev","coefficients":["1/2",0,0,0,0,0,0,0,0,0,0,0,"1/2"],"error":"1/100"}
~~~

Use `"basis":"power"` for monomials. Give coefficients in increasing degree, with no trailing zeros. Use integers or quoted rational values such as `"1/3"` or `"0.125"`. JSON floating numbers and duplicate keys are rejected. Choose positive integer `k` and `q`, degree at most $2kq$, and a nonzero polynomial. A direct exact input must be nonnegative on the real line. Inputs may be unnormalized. Supply just the polynomial multiplying the weight $\rho^k$ for a trace application. The compiler does not remove a low-order part. A relative input must include `relative_error`. The other solvers use `error` for the maximum absolute change in the response on $[-1,1]$.

| Output of the general product checker | Meaning |
| --- | --- |
| `amplitude` | Enclosure of the raw squared scale $A=\prod_j\|F_j\|^2$ for the selected algebraic product. The name is historical. |
| `response_norm`, `norm` | Continuous norm enclosures for the response $S$ and target $R$ |
| `normalized_sq` | Enclosure of $K^2=A/\|S\|$. Take the square root to compare with the norm product in the worst-case theorem. |
| `bias` | Upper bound on $\|S-R\|$ |
| `optimality_for` | Identifies which polynomial was partitioned. For a perturbation the optimality claim can concern the changed response only. |
| `optimal` | When present and true, the exhaustive comparisons or exact endpoint tests prove an optimal allocation. Its value can still be an interval. |
| `implemented`, `rounding` | External scale for the bounded dyadic filters and certified rounding residual before gate synthesis |

The rational inputs and certificates are authoritative. Text summaries can be rounded outward. For sums or scored outcomes the reported range is a bound for a different representation. No universal measurement lower bound follows by squaring any of these scales.

## Choosing a method

| Problem | Generator and independent check |
| --- | --- |
| Direct with optional slack | `run.py INPUT PROOF --method exact`, then `check.py INPUT PROOF`. Try `improve.py INPUT NEW --resume PROOF` for minimum active bins and a determinant exchange. |
| Angular assignment | `angles.py INPUT PROOF`, then `check.py INPUT PROOF`. Use `--resume OLD` to keep the old root enclosures and compare their assignments with the two angle rules. |
| Small optimum | Add `--exhaustive` for at most 14 objects. The number of partitions can be very large even below this cutoff. |
| Quadratic cap | `pairing.py INPUT PROOF`, then `pair_check.py INPUT PROOF`. The assignment uses positive rational ratios, and all singleton and pair lower inequalities are checked. `--max-ratio` controls the requested certificate on the squared cost. |
| Two-bin proof at saturation | `count_search.py INPUT PRODUCT TREE`, then `count_check.py INPUT PRODUCT TREE`. Use `--resume` to continue a partial proof. |
| Two real probes | `peak_check.py INPUT PRODUCT` bounds the optimum from the individual objects and a sort. |
| Paired exterior slopes | `paired.py SLOPES RESULT` for two odd-cap bins. Add `--decision` to test only for unit cost. |
| Higher degrees at saturation | `cover.py INPUT PROOF`, then `cover_check.py INPUT PROOF`. See below for budgets and refinement. |
| Additive approximation | `run.py INPUT PROOF --method carrier` or `--method mesh`, then `check.py INPUT PROOF`. Partition the changed polynomial and prove its distance to the input. Compare the remaining statistical budget. |
| Relative approximation | `relative.py INPUT PROOF`, then `relative_check.py INPUT PROOF`. Use `--dyadic` on the checker to require an implementation with a separately checked quotient. |
| Score all outcomes | `run.py INPUT PROOF --method effects` and `check.py INPUT PROOF`. For the extra pointer measurement use `pointer.py` and `pointer_check.py` on [this case](../pointer/input.json). |
| Signed products | `run.py INPUT PROOF --method squares` or `--method appendix` and `check.py INPUT PROOF`. The latter requires even input and reports its own depth. |
| Gate sequences and shot budgets | `walk.py` and `walk_check.py` for one supported response, or `plan.py` and `plan_check.py` for a full menu |

Exact input coefficients are converted to integer square-free layers. Linear and quadratic layers use rational arithmetic and integer square roots for the centers. Higher degrees use numerical starts followed by fixed-point Newton steps. For an odd-multiplicity layer with apparently real roots, the solver can also retry neighboring pairs using a local quadratic expansion with rational coefficients. This retry is a proposal and can fail on closely spaced clusters. Increase the root precision for unresolved disks or try another representation. Integer residuals and disjoint disks certify each layer. Repeated roots remain separate indexed objects. The factors are given exactly by those objects plus the positive leading scale, with conjugation and redistribution of scalars immaterial to norms. A tuple of indices refers to the disk order, with each pair represented in the upper half-plane and each real root used at half multiplicity.

For example, the polynomial $(1-x)^2+10^{-16}$ stays positive. Its constant coefficient rounds to one in ordinary double precision. Preserve it as a string.

~~~sh
out=$(mktemp -d)
printf '%s\n' '{"k":2,"q":1,"coefficients":["1.0000000000000001",-2,1]}' > "$out/near.json"
python3 -BO run.py "$out/near.json" "$out/proof.json" --exhaustive
python3 -BSO check.py "$out/near.json" "$out/proof.json"
python3 -BO plan.py "$out/near.json" "$out/menu.json"
python3 -BSO plan_check.py "$out/near.json" "$out/menu.json"
~~~

The normalized squared cost is one. Under the default assumptions on this unnormalized input, the sufficient budget for the exact candidate is 47,218 shots. The all-outcome candidate uses 188,871. Both are certified upper budgets for these specific plans.

For the determinant method use `improve.py`. A raw Vandermonde product can be identically zero over all neighbors of a poor partition. The program assigns distinct rational proxies with error at most $3/(1024q^3)$ for the true roots or skips that proposal if the isolating radii are too large. It stops once no exchange improves the determinant product by more than two. It then evaluates the original algebraic objects. The [exchange proof](https://github.com/nazeeh111/open-physics/blob/main/problems/parallel-qsp/tradeoffs/paper/inflation.tex) bounds the distortion at saturation. The test `regress.py --large` starts from six copies of each endpoint in separate bins and checks recovery of a cost-one split.

The fast candidates use cyclic and alternating orders, a five-moment hierarchy, shuffles and a local exchange. `run.py` defaults to seed 19043 and 40 shuffles. Increase `--bits` for tighter norm enclosures, or `--root-bits` for the initial disk precision. Extreme conditioning can defeat numerical root proposals, and Bernstein subdivision or JSON integer size limits can stop large computations. An exception is not a proof of infeasibility. The constructive asymptotic bounds in the paper do not provide a runtime guarantee for these heuristics.

### Balancing the angles

On dense real grids, consecutive objects can often be grouped cheaply.
The [angle rule](angles.py) takes batches of `k` in order of increasing
angle. It gives the largest angle in the batch to the smallest running
sum, breaking ties by index. It compares the result against cycling
in the same order. A restart can add both rules to a certified product
with any of the existing direct proposals. The following commands
keep the supplied input and checkpoint intact.

~~~sh
out=$(mktemp -d)
python3 -BOu angles.py ../angular/sine-4/input.json "$out/sine.json"
python3 -BSOu check.py ../angular/sine-4/input.json "$out/sine.json"
python3 -BSOu angles.py ../results/wave-2-4/input.json "$out/more.json" --resume ../results/wave-2-4/exact.json
python3 -BSOu check.py ../results/wave-2-4/input.json "$out/more.json"
~~~

Angles are rational multiples of $\pi$ proposed by floating-point routines.
A proxy for a complex root need not be close to its disk representative.
The [independent audit](angle_check.py) verifies both assignments and
bounds the largest batch span, total proxy displacement and logarithm
of the normalized amplitude cost of `angles`. These three fields are
`angle_width`, `angle_displacement` and `angle_log_cost`. They refer
to the balanced proposal even if the verifier chooses a cheaper one.
Actual cost enclosures use the original root disks. Padding an incomplete
batch uses constants. A constant target needs no allocation.

On the [53 benchmark responses](../angular/grid.csv), this proposal
improves on the saved stride rule 41 times. It loses to the reversing
rule 16 times. The other comparisons with these two methods overlap at
the certified precision. The [marked-site examples](../angular/marked.csv)
include cases where balancing beats both. Use the cost enclosures for
the actual input when choosing a method. The comparison script reconstructs
the stride, reversing and moment assignments from the certified centers, including the generator's
floating-point phase ordering for the reversing rule. The arithmetic
bounds use the saved assignments regardless of the method of discovery.
A change of platform that changes the ordering can fail the provenance check.

### Smaller norm certificates for large products

When a rational center polynomial has very long coefficients, try
`angles.py --compact`. This option rounds its coefficients down on a
dyadic lattice before subdivision and adds the sum of the discarded
parts to the norm error. The root enclosure errors are still charged
separately. A second option inside this method uses the sum of absolute
Chebyshev coefficients as an upper bound when a rational probe is
already close. This is useful on highly oscillatory examples. The
choice of method affects cost and speed. All bounds pass the same
independent arithmetic checker.

~~~sh
out=$(mktemp -d)
python3 -BOu angles.py ../angular/sine-64/input.json "$out/proof.json" --compact
python3 -BSOu check.py ../angular/sine-64/input.json "$out/proof.json"
python3 -BSOu check.py ../angular/sine-64/input.json ../angular/sine-64/compact.json
~~~

The last command replays an existing proof. For $q=64$, the algebraic
squared cost is 16 and the rounded implementation uses a multiplier
below 16.0000001 with residual at most $2^{-44}$. The cyclic squared
cost is 268435456. The [Lean proof](../lean/Tradeoffs/SinSquare.lean)
establishes the optimum for the family. The [certificate checker](check.py)
handles the individual filters. Their real and imaginary power
coefficients must be dyadic. The common scale may be rational.

## Relative error and resumption

For the degree-16 input at cap five the extremal quartic certifies the minimum squared scale $5.967337889\ldots$ at relative tolerance 1%. At cap six the lower bound $0.99$ is attained. Try an interrupted search and then recheck the printed factors.

~~~sh
out=$(mktemp -d)
src=../relative/edge-2-6/input.json
python3 -BO relative.py "$src" "$out/partial.json" --limit 2
python3 -BO relative.py "$src" "$out/full.json" --resume "$out/partial.json"
python3 -BSO relative_check.py "$src" "$out/full.json" --dyadic
python3 -BSO relative_check.py ../relative/edge-2-5/input.json ../relative/edge-2-5/proof.json --dyadic
~~~

`--limit` caps the total extra amplitude degree tried, including retained trials. `--resume` validates the old target, bounds and candidates and adds missing families. Old entries keep their original precision. On a tie in the algebraic upper bound a resumed search retains the current choice and its verified implementation, unless implementation is disabled. `--reuse PROOF` can transfer a previously checked solution for the same polynomial and tolerance when neither the width nor the cap decreases. It reprices the proposed rows on the new root disks and checks the result again. A rejected candidate or lack of improvement leaves the original selection in place. Use a fresh destination. The [cap-six case](../relative/edge-4-6/proof.json) for four slots reuses the [cap-five solution](../relative/edge-4-5/proof.json).

The search keeps all prescribed root objects and varies the multiplier. It tries Chebyshev perturbations and cycles of roots of unity. A two-site assignment accounts for displaced roots. `--adjust N` also tries to make the bins peak at the same endpoint by moving just the additional roots in up to `N` starting partitions. Numerical least squares and a cosine grid supply proposals. The certificate proves a full-interval quotient bound. The rejected [coarse example](../relative/coarse.json) illustrates why the second step matters.

For a target with Gaussian rational amplitude roots the solver attempts a dyadic filter program. Coefficients of a bin are scaled together or computed from dyadic slopes. The independent verifier expands the actual implemented polynomial as exactly $RH$, with $|H-1|\le\epsilon$ on the interval. `--algebraic-only` skips the implementation. Some inputs, including $T_8^2$ at cap five, have no rational relative program at any precision. See the coefficient-field theorem. A dyadic filter certificate does not prove that rounding a synthesized circuit preserves real zeros.

[relative/costs.csv](../relative/costs.csv) uses raw squared units throughout. `lower` and `upper` enclose the selected candidate. Only rows marked `optimal` certify the minimum. `exact` is the analytic optimum with zero tolerance at the same cap. `before_adjust` is the best upper bound among the non-refined multipliers. `dyadic_A` bounds the external multiplier for contracting filters. `scaled_lo` and `scaled_hi` bound this multiplier times the product of the actual squared filter norms. The flags `multiplier_floor` and `scaled_floor` record proved equalities to $1-\epsilon$ in these saved programs. A false flag alone says nothing about feasibility of other programs.

### Checking a deterministic sampling step

The [finite determinant rule](ensemble.py) computes conditional averages
on an integer grid with positive rational weights. Run
`python3 -BSO ensemble.py` to compare its restricted determinants
with explicit enumeration. For example, from the software directory
the following selects two bins for the weighted evaluations at
$-8,8,\mathrm i$.

~~~python
from ensemble import choose
left, right, before, after = choose(
    [-7, -3, -1, 2, 5, 7], [(-8, 0, 1), (8, 0, 1), (0, 1, 2)])
~~~

The output includes two groups, the starting mean of the
sum of squared monic moduli with the indicated weights, and its
value for the chosen allocation. The last value cannot exceed
the starting mean. This checks a part of the sampling theorem.
The function does not certify a uniform norm or implement the
continuous covering procedure.

### Short groups and exact conditional comparisons

For two saturated bins use [cells.py](cells.py) on its own or to
improve a checkpoint. For a reproducible example in this directory run

~~~sh
out=$(mktemp -d)
src=../results/thermal-2-10
python3 -BSO cells.py "$src/input.json" "$out/local.json" --resume "$src/mesh.json" --bits 28
python3 -BSO check.py "$src/input.json" "$out/local.json"
python3 -BSOu cells_study.py
~~~

Without a checkpoint a new run starts from the compact angle
implementation and needs NumPy for root discovery. Use `python3 -BO`
in this case. A checkpoint preserves its response, root enclosures
and earlier candidates. A tie retains the old program. A second
resume checks the stored cell choices and regenerates the selected
cell implementation to compare its coefficients and external gain. Choose a new destination.

Each short group has two, three or six indices except at the end.
Its local weights are positive integer approximations to the
complementary Vandermonde law on separated proxies.
The generator fixes one group at a time using exact integer
comparisons of conditional means on an auxiliary grid. It also
tries exchanges. Group sizes and the finite objective differ
from the asymptotic algorithm. The continuous verifier checks
the selected bins, filters and residual independently of how
the proposals were made.

[The table](../cells/study.csv) covers the 16 direct responses at
full degree with two bins and cap at most twelve in the main study.
Each JSON file adds candidates to its baseline certificate.
`cells_study.py` checks the extensions. It rebuilds the grid proposals
from the root list alone and checks integer costs by direct enumeration
on small cases. To regenerate the extensions under a new directory
run `python3 -BSOu cells_study.py --generate --root "$out/rebuilt"`.
The generation command reuses saved results after verification.
`hit` records whether the allocation agrees with the reference optimum
up to identical copies and bin labels. The one false entry has an
independently checked tie. A blank means the baseline supplies no
optimality result. The column `grid_ratio_hi` compares the best grid prices after and
before exchanges across all starts. The two winners can come from
different starts. Each grid price is the product of squared proxy maxima.
`first` and `swap` bounds use the actual squared scales. `used_hi`
covers the implemented filters. In the example above the initial winner makes no swaps. A different
start wins the grid search after one swap and still costs more on the
full interval. The verifier keeps the initial winner.

The separate [larger table](../cells/large/study.csv) covers the three
direct responses on `edge-2-32`. Run this slower check separately.

~~~sh
python3 -BSOu cells_study.py --large
python3 -BSOu cells_study.py --large --generate --root "$out/rebuilt"
~~~

At full degree the exact target has one object at $-1$ and 63 at
$1/31$. Every allocation is equivalent. The bin with the exceptional
object peaks at 1 after normalization, and the other peaks at $-1$.
Their squared cost is $(16/15)^{64}$. The program tests the interior
critical value too. This is an analytic optimum even though the table's
`optimum` flag from exhaustive enumeration is false. For the mesh
perturbation, the squared scale on the same response decreases from
about 2.42467 to 2.41236. This compares the best member of each
specified search. It does not prove that the latter is optimal.

### Cyclic exchanges and what they certify

In a cycle of distinct bins, each sends a group of the same size to
the next bin. [The search](cycles.py) works with an existing saturated
product and retains the previous answer if the bound does not improve.
[The reader](cycle_check.py) independently bounds the ratio of every
permitted neighbor's squared cost to the cost of the selected partition.
It uses the actual root disks, with one lower probe per directed edge
and continuous upper bounds for the old rows. It checks the ratio by a
second path recursion. A lower bound of one rules out strict improvement
by that family of moves. A smaller bound is valid even when the exact
answer happens to be locally optimal.

~~~sh
out=$(mktemp -d)
d=../cycles
python3 -BSOu cycles.py "$d/input.json" "$d/initial.json" "$out/win.json" \
  --length 3 --sizes 1 --certificate "$out/arcs.json"
python3 -BSOu cycle_check.py "$d/input.json" "$out/win.json" "$out/arcs.json"
python3 -BSOu cycles.py "$d/input.json" "$out/win.json" "$out/restart.json" \
  --length 3 --sizes 1
cmp "$out/win.json" "$out/restart.json"
~~~

For these three pairs all 12 single exchanges are worse. Moving one
root from each of the three bins in a cycle reaches the unique optimum
among all 15 unordered partitions. The replay checks the exact fraction
for each pairing using endpoints and the stationary point. In this
example a restart makes no further move. On a different input, a new
run can continue the search after the previous iteration limit.

For a larger application, try the entropy example.

~~~sh
d=../results/entropy-3-8
python3 -BSOu cycles.py "$d/input.json" "$d/mesh.json" "$out/entropy.json" \
  --length 3 --sizes 1 2 --rounds 5 --density 12 --certificate "$out/arc-entropy.json"
python3 -BSOu cycle_check.py "$d/input.json" "$out/entropy.json" "$out/arc-entropy.json"
python3 -BSOu cycle_study.py
python3 -BSOu cycle_study.py --generate --root "$out/cycles"
~~~

For each group size $a$, the states include every $a$-subset in each
bin. There are $k\binom qa$ states and $k(k-1)\binom qa^2$ directed
edges. A path may visit each bin at most once. Keeping a best path per
state and visited subset is exponential in the allowed number of bins.
Use small groups. The search needs positive grid lower bounds on
incumbent rows. Increase `--density` or refine coarse disks if the trial
fails. The grid trajectories are heuristics. The separate bounds apply
to all cycles up to `--length`, with the *same* specified outgoing size
at each visited bin. The tests use all bin pairs or triples and `a=1`,
adding `a=2` at cap eight. They do not cover all joint reallocations.

[The table](../cycles/study.csv) has eight selected development cases.
The two entropy perturbations and one endpoint perturbation improve,
as does the constructed three-bin example. The exact entropy response
at cap eight is still cheaper than either tested perturbation under
the stated shot budget. In both the cyclic and larger two-bin tables,
`before` and `after` refer to unnormalized squared norm products.
The shot columns use the dyadic filter multiplier, scalar and rounding
bias and application remainder, at error $1/40$ and failure $1/20$.
A blank records a bias bound that exhausts the error budget. This
ideal-filter comparison excludes additional gate synthesis error.
It can differ from the circuit-level columns in the main table.

The finite endpoint proof in the paper gives a separate
worst-case construction from indexed approximations. The practical
programs do not implement its full selection procedure or claim its
asymptotic bound for their heuristic outputs.


## Two-bin proofs, paired slopes and Gaussian filters

For a full response of degree $4q$ at two slots start with a verified product. Generate a count tree using NumPy. Then replay it using only integer and rational arithmetic.

~~~sh
src=../results/complex-2-4
out=$(mktemp -d)
python3 -BOu count_search.py "$src/input.json" "$src/exact.json" "$out/tree.json" --budget 1
python3 -BSOu count_check.py "$src/input.json" "$src/exact.json" "$out/tree.json" --partial
python3 -BOu count_search.py "$src/input.json" "$src/exact.json" "$out/tree.json" --resume
python3 -BSOu count_check.py "$src/input.json" "$src/exact.json" "$out/tree.json"
~~~

The first pass visits one search node. It leaves 35 labeled partitions open, modulo bin exchange. The resumed example covers 34 alternatives by lower bounds and identifies the selection once. The reported ratio of one on squared cost proves optimality. For a modified polynomial the comparison is with the optimum of that same modification.

- `--budget` bounds newly expanded nodes in one invocation. Checkpoints are replaced atomically after a successful invocation. Resume checks the existing prices and tree, including group counts and covered labels. A null branch still needs exploration. A terminal `-1` records an allocation the search could not certify. A partial proof with either kind of open branch cannot give a global ratio. A zero marks the selected assignment, possibly with interchangeable copies from a single certified layer.
- `--factor 101/100` asks for a bound of 1.01 on the squared cost ratio. Keep the same factor and ordering on resume. A looser tolerance or a different selected partition should start a new tree. Increase `--density` to try more probes. Try `--split one --mixes 0` for prefix branching with one probe pair per test. The default splits a group in half and can use a convex combination of probe pairs. `--split wide` first splits a largest free group. A completed search does not establish that any of these choices is fastest.
- `--improved NEW_PRODUCT` copies the input product or writes an improved selection based on the unresolved terminal assignments. The replacement needs a strict interval comparison, with a fresh lower bound for the incumbent if useful. This can miss real improvements when the enclosures overlap. Start a new tree for a changed selection. The original tree still refers to the original selection.
- `count_check.py` uses directed binary logarithms of lower squared distances at rational probes. Within each group the required number of smallest differences gives the minimum price. An exception for the winner uses the gap to the next allocation. Both copies and ties matter. `count_study.py` replays the [21 trees](../counts/trees/study.csv), restores the saved thermal mesh improvement from [short groups](../cells/thermal-2-10-mesh.json), explicitly checks the small partitions, and checks 240 directed logarithms against rational series. `--history` also repeats the proposals, restart and improvement controls. These finite trees may fail to close on other inputs.
- For any slot count `peak_check.py INPUT PRODUCT` gives a quick additional bound from the endpoints. Use `--left=-1/2 --right=1/2` for a different pair of probes. The lower bound discounts the objects with the largest ratios between their preferred and other probes. At odd full caps it can also certify equality at the endpoints by the Bernstein controls and exact ordering inequalities.

### Paired real roots outside the interval

For an odd cap $q$ of at least three, supply a JSON array of $q$ rational slopes $0<c_i<1$. This represents the response $\prod_i(1-c_i^2 x^2)^2$ with two bins. The first $q$ labels mean $1+c_i x$ and the next $q$ mean $1-c_i x$. Indexing starts at zero. The second bin consists of all labels omitted from the first.

~~~sh
out=$(mktemp -d)
printf '%s\n' '["1/4","1/3","7/12"]' > "$out/slopes.json"
python3 -BSOu paired.py "$out/slopes.json" "$out/unit.json" --decision
printf '%s\n' '["1/2","1/2","1/2"]' > "$out/equal.json"
python3 -BSOu paired.py "$out/equal.json" "$out/opt.json" --bits 30
~~~

The first case admits cost one. In the second, the exact minimum amplitude product $K$ is $1024/729$. The response already has norm one. `amplitude` encloses $K$ and `squared` encloses $K^2$. When no unit allocation exists, the quantitative mode produces a bin and upper and lower bounds whose ratio for squared cost is at most $1+2^{-b}$ at `--bits b`. The program uses rational derivative bisection and rounds the final intervals outwards. A false `certified` flag leaves exact ranking unsettled. The unit decision itself is exact. The implementation uses the candidate theorem and skips the general resultant comparison. Enumeration can be expensive away from the range where sorting suffices.

### Gaussian checks

These examples separate choosing the response from allocating the roots of a fixed response.

1. [Near-best polynomial accuracy](../counts/peak/study.csv) compares four caps on each of six rational projections of $\exp(-x^2/16)$. Each case includes the disjoint root disks and allocations. `peak_check.py` reconstructs the coefficients and the upper and lower bounds on approximation error. The mirrored pairs, endpoint ratios and interval derivative tests prove exact optimality for each fixed projection. These very small errors describe algebraic polynomials before rounding into gates. The [larger replay](../counts/peak/large.csv) covers degrees 192 and 240.
2. [Exterior roots](../counts/gaussian.csv) use two slots for $\operatorname{Tr}(\rho^2\exp(-\rho^2))$. Separate evidence covers approximation bias, polynomial identity, optimality for the chosen polynomial and realized probability errors in the ideal walk model. The [degree-127 cap](../counts/large.csv) has a tree with one split and 127 prices. A shorter Taylor design and a [quartic program](../counts/budget.json) show why choosing the polynomial matters. The quartic minimizes the specified sufficient count times total degree with error $1/40$ on the whole scalar interval and failure probability $1/20$. This does not rule out cheaper estimators.

3. [Varying the accuracy](../counts/precision/study.csv) compares 24 responses for $\exp(-x^2)$. The formulas in [the reader](precision_check.py) test either a change in the highest Chebyshev coefficient or interpolation with $l$ prescribed opposite pairs of real zeros. Upper error bounds include the Taylor remainder. The singleton columns give both the interval optimum and the global-square optimum for the exact response. Each of the 12 shifts also has a unique optimum on labelled cubic partitions up to bin order. The [strict price test](row_prices.py) checks every triple at rational probes. These examples have no gate-error allowance. They compare local caps on fixed polynomials.

4. [Variable cubic width](../counts/width/study.csv) holds each of eight projections fixed. The first two columns are the degree parameter and available slots. `raw_low` and `raw_high` enclose the proposed cost at exactly that width. `active` selects the best earlier or current row, and `achieved_high` pads with ones to fill any extra slots. `lower` bounds all partitions. `ratio_upper` divides the padded upper bound by the lower bound before display rounding. The first width reaching 1.01 is minimal in all eight cases since the previous width is excluded. The comparison is for that projection. The three-probe certificate also works on other fixed direct responses at odd caps.

5. [A choice of cubic filters](../counts/flat/study.csv) comes with exact minima for a different task. Each row is a normalized Gaussian approximation with multiplier one before rescaling. The table gives bounds on the unscaled error, a bound `quotient_upper` on the error divided by $x^2$ and a sufficient tolerance `sufficient_error` for an exactly optimal multiplier after rescaling. The last column says when the next Laurent coefficient rules out cap two at this width and tolerance.

~~~sh
case_dir=../results/complex-3-3
python3 -BSO three_probes.py "$case_dir/input.json" "$case_dir/exact.json" --at 0 -1 1
python3 -BSOu width_study.py
python3 -BSOu flat_study.py
python3 -BSOu kernel_game.py
python3 -BSOu spare_arc.py
~~~

#### Design a Gaussian with a specified width

~~~sh
out=$(mktemp -d)
python3 -BSO flat_combine.py solve "$out/filter.json" --slots 8 --tau 1 --error 1e-27
python3 -BSO flat_combine.py verify "$out/filter.json" --slots 8 --tau 1 --error 1e-27
python3 -BSO flat_combine.py solve "$out/mix.json" --slots 16 --tau 5/2 --error 1e-7
python3 -BSO flat_combine.py verify "$out/mix.json" --slots 16 --tau 5/2 --error 1e-7
~~~

Each result carries its own coefficients. The verifier uses the target supplied on the command line and does not read the catalog. In a block, interpret a pair of integers as the real and imaginary numerators of a complex number with denominator $2^{\mathrm{bits}}$. A row of three such numbers $(a,b,c)$ specifies the amplitude $(1-a y)(1+b y)(1+c y)$ and a second amplitude at $-y$, where $y=x\sqrt{s}$ and `scale_squared` is $s$. Use the squared moduli. Apply `repeat` to the entire block and use unit probabilities for `constants`. The external multiplier is $1-\eta$. This gives the ideal polynomial response. No gate implementation is implied.

The first example needs all eight slots under the catalog bound and rules out cap two even with arbitrary multiplier. With the catalog prices the planner finds the fewest active slots satisfying the sufficient bound by dynamic programming. For fixed blocks a linear program in the scales has an optimum at a vertex, which has at most one fractional scale. The full blocks have total Gaussian parameter in multiples of $1/16$. The planner tries each fractional last block. A failed search means that these entries and sufficient bounds did not give a plan.

To regenerate in separate directories from the certified projections and the supplied numerical starting points, use

~~~sh
out=$(mktemp -d)
python3 -BSOu width_study.py --folder "$out/width" --generate
python3 -BSOu flat_study.py --library "$out/flat" --from-recipes ../counts/flat/recipes.json
python3 -BSOu flat_study.py --library "$out/flat"
~~~

The last two searches at the highest degrees can be substantially slower than verification. Repeat the same generation command after an interruption to check and reuse completed files. The supplied initial values reflect a search over scales and numbers of harmonics, including unsuccessful trials. Newton iteration need not converge on other inputs. `flat_check.py` uses integer polynomial multiplication, Bernstein controls and an independently truncated exponential. `kernel_game.py` bounds the continuum threshold, and `spare_arc.py` checks the 132 curvature boxes for the different, fixed-accuracy width theorem.

#### Other Gaussian replays

~~~sh
python3 -BSOu precision_study.py
python3 -BSOu peak_study.py
python3 -BSOu szego.py
python3 -BSOu gaussian_study.py
python3 -BSOu gauss_budget.py
python3 -BSOu paired_tests.py
python3 -BSOu count_study.py
~~~

The separate larger tests can take appreciably longer.

~~~sh
python3 -BSOu peak_study.py --large
python3 -BSOu gaussian_study.py --large
~~~

Rebuild the examples in a fresh directory. The projection generator uses the limiting curve to start a Newton iteration and then requires exact disk checks. The last four commands use NumPy. Use the same output root to resume by rechecking existing examples.

~~~sh
out=$(mktemp -d)
python3 -BSOu peak_study.py --root "$out/peak" --generate
python3 -BSOu peak_study.py --root "$out/peak" --generate --large
python3 -BOu gaussian_study.py --root "$out/gaussian" --generate
python3 -BOu gaussian_study.py --root "$out/gaussian" --generate --large
python3 -BOu count_study.py --root "$out/trees" --generate --history
python3 -BOu gauss_budget.py --file "$out/budget.json" --generate
~~~

Use a fresh path for `gauss_budget.py --generate`. For replay of that particular file omit `--generate`.

Regenerating the 24 accuracy examples needs the separate SciPy proposal environment described below. The reader runs without NumPy or SciPy. The generator checks each file before storing it. Rerunning with the same directory replays recognized cases and resumes the rest. A failed test leaves earlier cases usable. Different numerical proposal engines can return different valid prices.

~~~sh
out=$(mktemp -d)
python3 -BOu precision_study.py --generate --root "$out/precision"
python3 -BSOu precision_study.py --root "$out/precision"
~~~

### A strict price test for a selected partition

The following commands work from this directory with a saturated direct checkpoint. Use the SciPy proposal environment for the first command that calls Python. Replay is independent of the solver. The example checks all 84 triples.

~~~sh
p=../results/complex-3-3
out=$(mktemp -d)
python3 -BOu row_prices.py "$p/input.json" "$p/exact.json" "$out/prices.json" --generate
python3 -BSOu row_prices.py "$p/input.json" "$p/exact.json" "$out/prices.json"
~~~

The prices cover each selected row's upper norm bound. Every other row must beat its price product at a rational probe. Cancelling any common rows of two covers proves strict optimality up to row order. A label is a root occurrence. Coincident labels can give ties. A tied optimum, a numerical failure or a weak test may prevent a certificate. Failure does not decide optimality. The number of possible rows is $\binom{kq}{q}$, so use small local caps. If the checkpoint changes the response, uniqueness is for the changed algebraic polynomial. Rounding is separate.

## Higher-degree certificates

A direct certificate prices individual objects and checks every possible local row with an exact rational probe. This can be enough to prove a ratio. For exact optimality the checker can also exclude the winning allocation and equivalent partitions while bounding all other covers. It verifies every branch, including local subset penalties. Branch limits, a numerical solver's success status and its internal gap have no evidentiary value. Search failure can leave a weaker certified ratio.

~~~sh
p=../covers/cheb-24-3
python3 -BSO cover_check.py "$p/input.json" "$p/proof.json"
python3 -BSO cover_study.py --case cheb-11-3 --case cheb-12-3
~~~

To regenerate the 72-object search, in the optional cover environment run

~~~sh
p=../covers/cheb-24-3
out=$(mktemp -d)
python3 -BO cover.py "$p/input.json" "$out/base.json" --nodes 4000 --seconds 15
python3 -BO cover_refine.py "$p/input.json" "$out/base.json" "$out/proof.json" --guide "$p/proof.json"
python3 -BSO cover_check.py "$p/input.json" "$out/proof.json"
~~~

A compatible guide reuses subsets and branching choices. Omit `--guide` to rediscover them. `cover.py --resume FILE` accepts an existing direct or cover proof. It checks and reuses a partition, without restoring a solver's in-memory search tree. The row count grows as a binomial coefficient. The default limit is 300,000 possible rows. Replay of fixed proofs is much cheaper than searching again. The largest example has 59,640 possible triples and a second pricing stage using 34 subsets.

For a strict proof with a single partition into reference classes and distinct objects at full degree, run `python3 -BSO optimal_count.py --input INPUT --proof PROOF`. This counts optimal root partitions up to bin order. It bounds the count from below by certified endpoint rows and from above by retaining every row that could still tie. It fails if the counts disagree or a required hypothesis is absent. Run `python3 -BSO optimal_count.py` to reproduce [the 24 counts](../covers/ties.csv).

## Measurement assumptions and budgets

The observable is $\mathrm{Tr}(\rho^k R(\rho))$. Each direct or scored shot in the planner uses $k$ fresh copies for a cyclic test and the indicated local filters. The walk uses an ideal controlled unitary signal and its inverse, plus the ancillas in the paper. The ideal model excludes state preparation, construction of the signal oracle, gate decomposition on a physical device, finite-device errors and loss. A gate file is a list of integer directions, each realizing the exact rank-one projection onto that direction, and an integer starting direction. The checker reconstructs the scalar response and bounds its residual on the interval.

`plan.py` and `plan_check.py` share `--eta` (total additive error, default `1/40`), `--delta` (failure probability, default `1/20`), and `--tail` (an additional deterministic approximation allowance, default zero). Include external bias when using an application polynomial. For example the entropy case assumes nonzero eigenvalues at least $1/3$. `menus.py --export entropy-3-8 --output FILE` prints the required tail for that case. The entropy estimate uses the subtraction and known linear trace in the paper.

The planner compares a range bound with a second-moment bound using a rational bounded influence function. It checks the chosen positive weights over the continuous domain. A histogram carries the method, the program fingerprint and lists of pairs `[negative,positive]` by row and count. The readout rejects a changed fingerprint or count total. The scripts for nonlinear spectral estimation use their own histogram format, confidence inequalities and access model. Try

~~~sh
python3 -BSO confidence.py ../statistics/edge-32-8.json
python3 -BSO sign_only.py ../statistics/edge-32-8.json
~~~

All reported shots are sufficient budgets in their stated models. In particular, a bound proportional to $K^4$ is not a lower bound on physical samples. Changing $k$ changes the observable unless a separate transformation of the target compensates for it.

## Replay and regenerate

~~~sh
python3 -BSOu verify.py --quick
python3 -BSOu verify.py --jobs 3
python3 -BOu verify.py --numerical --jobs 2
~~~

The second command includes the first. The last is a separate NumPy regression suite. Use `--list` for the named checks and `--only cover`, for example, to repeat an individual one. Processes run with assertions disabled so acceptance depends on explicit checks. The replay compares CSV bytes, tests tamper cases and checks that data files remain unchanged. It assumes local inputs of reasonable size. It does not sandbox hostile code or enforce memory limits.

For fresh data choose a new output directory. The following paths are independent of the saved proof files for the main, paired, relative and statistical grids.

~~~sh
out=$(mktemp -d)
python3 -BOu bench.py --output "$out/results"
python3 -BOu devices.py --root "$out/results"
python3 -BSOu report.py --root "$out/results" --write
python3 -BSOu angle_study.py --results "$out/results" --root "$out/angular" --generate --history
python3 -BSOu marked.py --root "$out/angular" --generate --history
python3 -BOu baselines.py --results "$out/results"
python3 -BOu matching_study.py --root "$out/matching" --generate --write
python3 -BOu relative_study.py --root "$out/relative" --generate --write
python3 -BOu rounds.py --root "$out/statistics" --simulate --fit
python3 -BSOu sign_only.py --root "$out/statistics" --write
~~~

`bench.py` resumes by checking the generator stamp, target and saved proof before reusing a completed case. It accepts `--case NAME` and `--method NAME` filters. The other generators recheck their saved inputs or certificates when rerun. Avoid `--rerun` or `--write` in the published grids when testing an alternative. A failed numerical run can be retried from a fresh output or from verified checkpoints.

The following generation commands use the included main study as their starting point. The last uses the optional SciPy environment.

~~~sh
out=$(mktemp -d)
python3 -BOu additional.py --root "$out/extra" --generate --write
python3 -BOu menus.py --root "$out/planning" --generate --simulate --write
python3 -BOu pointer.py ../pointer/input.json "$out/pointer.json"
python3 -BSO pointer_check.py ../pointer/input.json "$out/pointer.json"
python3 -BOu cover_study.py --root "$out/covers" --generate --write
python3 -BSOu optimal_count.py --root "$out/covers" --write
~~~

`large_relative.py` checks the first successful cap of the high-multiplicity three-slot example. `python3 -BSO ../relative/replay.py` checks the four reported finite inequalities and two negative controls. The optional `--stage NEW_DIRECTORY` emits their exact Z-Factor inputs. From that new directory an installed Z-Factor launcher can record them with `research --record answer.json --goal-file objective.md --config project.json --run RUN_DIRECTORY`. The analytic steps connecting the inequalities to optimality are in the paper. `field_check.py` verifies the modular factor degrees and root positions of the two arithmetic examples. `matching_study.py` verifies the separate matching data it uses. `paper_tables.py` compares eleven typeset tables to the study CSVs and the quartic gate certificate.

## External comparison

[Cheng's public repository](https://github.com/kevinchengg/parallelQSP) contains `Parallel QSP.ipynb`, Git blob `71a6aef7f45ef377cc63bcf262bf1eed70c18b26`. The optional command `python3 -BO notebook_check.py /path/to/notebook.ipynb` requires the original bytes with SHA-256 `4f61121e7deb126d60c736ea50707186491eb67b599839145a186272098e9e7e`. It loads five inspected definitions from the matching file. It never runs notebook top-level code. The notebook is not bundled.

For a high part $R$ supply the descending coefficients of $x^kR$ to the routine. Normalize over the rationals before conversion to binary64. Match the proposed pairs to unused certified centers within $10^{-6}(1+|z|)$. Reject a competing distinct center within four times the nearest distance. On a complete match verify that the cyclic groups agree, then re-evaluate them with the same continuous certificate as the other partitions. Among the 25 exact inputs, nine matched, ten triggered the notebook's real-multiplicity rejection and six failed the distance test. These are properties of this adapter, input list and floating-point run. A numerical rejection says nothing about existence. The descending even-polynomial recurrence is checked separately in `compare.py` and `check.py`. See [the source audit](https://github.com/nazeeh111/open-physics/blob/main/problems/parallel-qsp/tradeoffs/PRIOR.md) for the scope of the comparisons.
