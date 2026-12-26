# Reversible lists and endpoint examples

The [second paper](../paper/endpoints.pdf) uses signed sublists to control the two ends of the interval. The small search in [reserve.py](../software/reserve.py) tries selected singletons and short odd sublists, solves for the rest by Vandermonde exchanges, and tests balanced orientations. It also tries [angular proposals](../software/angular.py). Its output is a feasible split. A separate complete search establishes the reference value for each performance ratio.

## Reading the comparison

The 16 two-thread inputs from [the original suite](../results/costs.csv) served as development cases. The [additional fourteen cases](validation-cases.json) were set after tuning the local rule. They include squared sines of odd Taylor degrees, squared cosines, Gaussians, rational filters and entropy transformations. These are held out from that tuning within one investigation. The comparison with matched swap depths and their combinations is retrospective.

- [comparison.csv](comparison.csv) records approximation or trace-error upper bounds, counts of proposals and finalists, and directed bounds on normalized squared costs. Each row has a corresponding JSON file. Its `feasible` record contains the proposed split and the witnesses for each stage. The coverage proofs for additional inputs are in [validation](validation/). Reference optimality means at least the certified tolerance. A separate flag is required for an exact minimizing assignment.
- [controls.csv](controls.csv) records a pool of 1,024 seeded balanced shuffles and local searches with the same two- and three-swap limits. [controls](controls/) contains the certificates. The joint control takes the smaller upper bound of the pool and the three-swap control.
- [quality.py](../software/quality.py) counts squared costs within a factor $1+10^{-8}$ of the optimal lower endpoint and rounds the worst *unsquared* ratio upward. On the additional set the individual three-swap searches reach 12 of 14 each. Both together reach 13, the same count as the joint control. Only the degree-44 Gaussian strictly improves over the joint control. In contrast, on the degree-44 cosine square with parameter seven, taking the new search alone raises the fourth power of the cost by 10.34% to 10.35% over the optimum. The selection rules do different amounts of classical work.
- `precision_check.py` repeats all reserve selections at the control's 36-bit norm tolerance. Only the degree-32 Lorentzian with parameter one changes its selected partition. Both choices there meet the threshold.

## Replaying the results

From [software](../software/) run the following in order.

~~~sh
python3 -BOu reserve_batch.py ../results ../reserves
python3 -BOu controls.py ../results ../reserves
python3 -BO quality.py
python3 -BOu precision_check.py
python3 -BO lag_limit.py
python3 -BOu edge_batch.py ../reserves
~~~

Without build flags, the batch programs recompute the tables from checked proof files and reject stale CSVs. Add `--build --regenerate` to each of the first two commands to test the proposal provenance as well. Rebuilding works case by case and reuses completed reference jobs. The performance numbers do not measure running time. The new selection is also available as an optional starting incumbent in [solve.py](../software/solve.py).

## Which lower bounds are certified?

- [six-check.json](six-check.json) is a count-based optimality proof for [six-types.json](six-types.json). The optima differ from what two locations can force at this degree. [Lean](../lean/README.md) proves the simpler strict comparison at eight directly for every admissible assignment.
- [edges.csv](edges.csv) and `edge-D.json` cover rational approximations to the four-location construction. The input is independently specified by `edge(n)` in [edge_batch.py](../software/edge_batch.py). All seven finite examples have a proved minimizing split. Squared cost is in `K2` and squared cost divided by $D$ is in `K2_over_D`.
- [lag_limit.py](../software/lag_limit.py) encloses the constants in the limiting family by rational inequalities. That proof uses the exact defining equations. The finite approximations by themselves would not prove a lower bound as $D$ tends to infinity.
