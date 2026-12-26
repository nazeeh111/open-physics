# Verifying the two-thread optima

[Second paper](../paper/endpoints.pdf) · [Software](../software/README.md) · [Search table](search.csv) · [Tighter checks](refined.csv) · [Gate counts](gates.csv)

The 34 inputs comprise 16 two-thread examples from the first paper, 14 additional filters set aside from development of the proposal rule, and four larger tests. The input polynomial is nonnegative on the whole real line. Factor norms are taken over the full interval $[-1,1]$. The results distinguish the minimum for a single exact product from the price of measuring a signed sum.

## Search and independent checks

For each input the file `NAME.json` stores a two-bin assignment, root disks, continuous norm witnesses and pairs of evaluation points. [The producer](../software/join.py) uses the even and odd indices of the root list as its two halves. [The checker](../software/join_check.py) uses two consecutive halves, different rounding and the reverse sweep. The halves index tables of partial products. They do not prescribe which roots go together in the answer.

- [search.csv](search.csv) records the first pass with a relative gap of $2^{-24}$ in **squared cost**. The columns `K2_lo` and `K2_hi` enclose the normalized squared optimum. The field `exact` specifies whether a minimizing assignment has been proved. `universal` means that the unit lower bound sufficed, possibly only within tolerance. A blank survivor count denotes a skipped sweep. Distinct survivors can have provably equal objectives.
- [refined.csv](refined.csv) accounts for the three cases that initially reached only the tolerance. The [tighter cutoff](refined/) uses 160-bit root centers, norm accuracy 62 and gap 48. At half-degree 24 the entropy minimum is exactly one. For the Gaussian with half-degree 22 the normalized squared minimum lies between 1.000000000592 and 1.000000000593. The [reduced entropy instance](halved/entropy-28-2-0.json) at half-degree 28 has both squared bin maxima at the left endpoint. Composition with $2x^2-1$ gives an exact minimizing assignment of cost one on the original interval. Together these checks provide a minimizing assignment on every case.
- [The standalone check](../checks/lorentz/) verifies the degree-44 rational filter against 352,715 competing assignments. It uses a separate disk argument, norm subdivision and direct enumeration. The original five proposals and the first 30 reference searches are compared by [join_batch.py](../software/join_batch.py) with `--controls`. The totals of 250 new pairs and 540,217 previous search nodes are different units. Each new pair can require processing exponentially many partial products.

## Depth, copies and the comparison class

The last 18 cases have additional comparisons. With $d$ the half-degree and $m=\lceil d/2\rceil$, the degree cap is $m$. The walk query charge per bin is its degree for definite parity and twice its degree for the general synthesis. [charges.py](../software/charges.py) uses the reflection symmetry of the certified root disks, and checks the alternative substitution for entropy at $d=28$. Eleven inputs force two odd degrees and have positive constant term, so both bins pay twice the cap under this rule. The other seven use definite parity.

- [resources.csv](resources.csv) compares raw amplitudes and weighted costs, before rounding rotations. `allocation_depth` is the sufficient charge for the allocation from the first search. `direct_source` specifies whether that allocation or the entropy composition is used. The degree-44 Gaussian is priced at the first-pass assignment to preserve the selection record. Its tighter optimum has a separate certificate. The decomposition columns include the original Appendix E recurrence, a cap-respecting recurrence and the [optimized signed words](basis/) at caps $m$ and $2m$. Both capacities allow cancellations. Single-copy controls use the response $xR(x)$, including randomized Chebyshev orders.
- [coupled.csv](coupled.csv) allows the same two-bin words together with odd serial Chebyshev orders, all through query depth $m$. The target is the same raw observable. A column for serial order $2i+1$ uses the quotient $T_{2i+1}(x)/x$. The [independent checker](../software/coupled_check.py) reconstructs the ordinary polynomial identity, checks every dual price, and verifies interpolation moments for the extra lower bounds `full_A_lo` and `full_W_lo`. Those lower bounds allow **arbitrary** bounded serial polynomials through the same degree with full degree charge. The [coupled certificates](coupled/) give separate expansions for the two objectives. Runs and expected total copies and queries use the amplitude-optimal expansion. The `W` columns use a separately optimized expansion.
- [gates.csv](gates.csv) uses rational [responses](responses/) and [rotation lists](circuits/) checked over the continuous domain. The direct query columns exclude state preparation, block-encoding construction and the permutation test. Each independent trial uses two supplied states. The bound on the rotation implementation is separate from approximation of the physical target. These are mathematical guarantees in the controlled-involution model. No hardware was run.

The sufficient trial prescription is $\lceil73780 A^2\rceil$ for additive sampling error 0.01 and failure probability at most 0.05. A smaller count under this convention does not imply smaller empirical variance or shorter hardware time. The weighted cost uses one plus peak query depth as a charge. The direct count is smaller on 15 of 18 cases against the optimized words at either cap, and on three against the mixed dictionary at $m$. All three of those direct schedules have depth $m$. The mixed weighted cost is smaller on every one of these filters.

## Reproduction

Run from [software](../software/) with CPython 3.12. The checks need only its standard library. The full search and extended basis replays can take substantial time. Batch generation reuses completed files and can be resumed case by case. Use the commands below without `--build` for read-only replay.

~~~sh
python3 -BOu join_batch.py ../joins --controls
python3 -BOu extended_basis.py ../joins
python3 -BOu refine.py ../joins
python3 -BOu coupled.py ../joins
python3 -BOu gate_batch.py ../joins
python3 -BO two_mix.py
python3 -BO sine_gap.py
python3 -BO assess.py ../joins
python3 -BO ../checks/lorentz/replay.py
~~~

For fresh generation, replace `../joins` with a distinct output folder and add `--build` to the first five commands, keeping their order. [assess.py](../software/assess.py) checks the resulting tables against each other after the full replays. The sine and standalone checks use the bundled inputs. For the individual solver and checkpoint options see the [software instructions](../software/README.md).

The fixed two-thread comparisons use a common depth cap for one theorem and full serial degree charges for another. [two_mix.py](../software/two_mix.py) verifies the exact finite calculations. The [squared-sine check](../software/sine_gap.py) verifies an amplitude advantage even against parallel words of arbitrary depth, with serial degree at most eight. Its biased version assumes odd serial polynomials and an error bound valid in every finite state dimension.
