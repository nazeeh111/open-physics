# Design a three-batch test of pair order

Can a lab establish that **every side pair leads both diagonals** in one four-qubit state and **both diagonals lead every side pair** in a second state? The comparison uses two-spin concurrence after tracing away the other sites. There is no spin randomization or pair selection.

**A prospective design needs 20,418 binary trials under explicit rate and detector assumptions.** That allocation minimizes a specified set of sufficient sample-size inequalities, including the choice of linear test direction. It saves 2,169 trials over three equal batches using the chosen direction. Other statistical methods, error budgets and target rates could change the requirement. No run was performed.

[Order theorem](order.md) · [Input](../examples/order-counts.json) · [Result](../reports/order-counts.json) · [Instrument](../quantum_ruler/order_counts.py) · [Tests](../tests/test_order_counts.py)

## Fixed plan

Number the sites clockwise around the square. A hit means that **both** disjoint pairs in a matching passed their maximally entangled state tests in one trial. Use all triggers in the denominator. The three batches can be interleaved according to a schedule set before observation.

| Preparation and joint effect | Target detected rate | Trials | Illustrative hits | First passing count with other two illustrative counts fixed |
|---|---:|---:|---:|---:|
| Initial, 12 and 34 | 0.78 | 5,641 | 4,400 | 4,214 |
| Initial, 23 and 14 | 0.66 | 8,746 | 5,772 | 5,586 |
| Later, 13 and 24 | 0.80 | 6,031 | 4,825 | 4,705 |

The initial targets are motivated by the [Wang et al. summary](valence.md#which-data-enter). The later target is a new preparation goal. Reusing that paper's pulse program does not guarantee it. The entries in the last column are three separate perturbation checks. Do not use the three minima together as a passing rule. Very high counts can also trigger the calibration check.

Before running, freeze the state preparation, dwell distribution, loss convention, site labels, effects, test direction, detector limits, risks and trial totals. A different run plan requires a new calculation. The trial counts exclude calibration work. The targets concern **mean detected hit rates**, including losses. Values at least as large as all three targets suffice for the power guarantee, conditional on the physical and independence assumptions.

Use independent bounded binary outcomes. Identical success probabilities within a batch are unnecessary. Require a single initial four-spin input for both side settings up to the stated transfer allowances, and a separately defined later input. Independently validate every joint effect, including storage during sequential readout and any exchange used to access a diagonal. For the reference state let $p_i$ be the ideal joint probability and $\mu_i$ the batch mean detection probability. Require
$$
 \mu_i\le u p_i+c,\qquad u=1-f,\quad c=f+\xi+u d .
$$
A sufficient calibration is the full effect bound $E_i\le fI+(1-f)P_i+\xi I$ and an upward change in ideal probability of at most $d$ between reference and assay. Use $f=0.01$, $\xi=0.003$ and $d=0.005$ here, so $c=0.01795$. These are assumed upper limits. A single negative-control rate cannot establish the operator bound. A false negative lowers power but need not be bounded to control false positives with this one-sided test. Calibration failure risk, if any, needs its own allowance.

## One decision with five checks

Let $H,V,D$ be the three true probabilities in the table's order. The [pair-order proof](order.md#exact-ordering-thresholds) gives the required strict inequalities
$$
 H>1/2,\quad V>1/2,\quad
 \min(3H+4V,4H+3V)>2+4\sqrt{HV},\quad D>3/4 .
$$
Choose the rational slope parameter $r=183/200$ before the trials. For any $2/3<r<3/2$ the linear majorant $2rH+2V/r\ge4\sqrt{HV}$ gives two sufficient tests with positive coefficients. They avoid sorting noisy estimates. Denote the five inequalities by $w\cdot p>b$.

| Check | Coefficients on $H,V,D$ | $b$ |
|---|---|---:|
| Horizontal majority | $(1,0,0)$ | $1/2$ |
| Vertical majority | $(0,1,0)$ | $1/2$ |
| First tangent | $(3-2r,4-2/r,0)$ | $2$ |
| Second tangent | $(4-2r,3-2/r,0)$ | $2$ |
| Later dominance | $(0,0,1)$ | $3/4$ |

For trial totals $n_i$ and detected hit fractions $\hat\mu_i$, require **all five** observed excesses to satisfy
$$
 w\cdot\hat\mu-ub-c\sum_i w_i
 > A\sqrt{\sum_i w_i^2/n_i},\qquad A\ge\sqrt{\log(1/\alpha)/2}.
$$
Use $\alpha=0.01$. Each test uses [Hoeffding's inequality for independent bounded variables](https://doi.org/10.1080/01621459.1963.10500830). In that sum a single trial has range length $w_i/n_i$. If the claimed reversal is false, at least one specific true inequality fails. The probability that **all** checks pass is bounded by the probability that this false one passes, at most $\alpha$. This is an intersection–union test. The five scores share counts and need no independence from each other. The decision risk applies only to the complete reversal. Do not select among slopes after observing these counts or interpret the five checks as simultaneous 99% intervals.

The instrument also charges one upper-tail probability $\beta/10$ for each of the two initial empirical rates and forms lower bounds on $H,V$ by subtracting the corresponding Hoeffding radii and $c$, dividing by $u$, then clipping below at zero. If even these floors violate the two-projector feasibility test, the output is `check calibration`. This check can withhold a declaration. Its false alarm probability under the assumptions is at most $\beta/5$. A conflict can reflect a statistical fluctuation or a failed physical premise.

## Why these batch sizes

Take $\beta=0.05$ as the maximum miss probability at the targets. Set $B\ge\sqrt{\log(25/(4\beta))/2}$. For each row compute the expected excess $g=w\cdot\mu_{\rm target}-ub-c\sum_i w_i$. Require $g>0$ and
$$
 (A+B)^2\sum_i w_i^2/n_i\le g^2 .
$$
Failing any one score at the target rates then has probability at most $4\beta/25$. Adding all five and both diagnostic tails gives $\beta$. This argument bounds misses uniformly at or above the target rates. The decision threshold is strict even when a sample-size inequality is an equality.

The program fixes $A,B$ by upward interval evaluation of the logarithm and square root. It reduces the log argument by powers of two, sums the first 15 odd terms in the twice-atanh series, bounds the tail and rounds each final radical up to 20 decimal places. The squared count comparisons and feasibility checks then use integers or fractions.

### Exact minimum at fixed slope

The third batch needs at least 6,031 trials independently of the first two. For the first two put $N=n_H+n_V$ and $j=n_H$. Each sample-size constraint has the form $a/j+b/(N-j)\le1$ with $a,b$ now denoting the two cost coefficients. Equivalently
$$
 j^2-(N+a-b)j+aN\le0.
$$
After clearing rational denominators the integer feasible interval follows from the discriminant by integer square root. Intersect four such intervals with $1\le j<N$. Feasibility is monotone in $N$, since adding trials cannot increase a cost. Bisection gives the smallest feasible total. With this slope $N=14,386$ fails. At $14,387$ all horizontal counts from 5,613 through 5,669 work. The plan picks the midpoint. Equal initial batches would need 7,529 each. The [tests](../tests/test_order_counts.py) independently enumerate all positive splits at both adjacent totals.

### Why a different tangent cannot lower this total

Set $P=(\mu_H-c)/u$ and $Q=(\mu_V-c)/u$ at the design targets. Define $e$ as the first common debit that removes strict ordering for floors $P-e,Q-e$. At least one initial inequality must fail there for **every** admissible slope. Otherwise those linear tests would force the very ordering that the [attaining state](order.md#constructing-a-state-that-attains-all-the-needed-extremes) disproves. For that row, $g\le u e(w_H+w_V)$. By Cauchy–Schwarz,
$$
 \sum_{i=H,V}w_i^2/n_i\ \ge (w_H+w_V)^2/N .
$$
Hence $N\ge ((A+B)/(ue))^2$ is necessary for the stated power prescription. A verified upper bracket $e\le0.025863602129$ already gives $N>14,386.75$. Our integer allocation attains the ceiling. This certificate of optimality covers all fixed tangents in this family with these risks. It makes no claim of optimality over all statistical tests, preparations or effects.

### A tighter check when the two initial rates are equal

With equal initial targets $m$, both tangents have coefficient sum $s=7-2(r+1/r)\le3$ and common gap $(m-c)s-2u$. Their weight vectors differ by $(1,-1)$. Average the two squared noise factors. The result is the squared noise factor for their mean weights plus $(1/n_H+1/n_V)/4$. Cauchy–Schwarz bounds this below by $(s^2+1)/N$. On the positive-gap interval $(s^2+1)/((m-c)s-2u)^2$ decreases with $s$. Hence
$$
 N\ge \frac{10(A+B)^2}{[3(m-c)-2u]^2}.
$$
At initial targets 0.74, 0.74 the right side is about 2721.98213. With $r=1$ the split 1,361 plus 1,361 reaches the least possible integer total. The field `optimality_proven_across_slopes` indicates that a lower bound matches the chosen allocation. False means the certificate did not decide optimality across slopes. The fixed-slope optimum is still proved.

## Replay or adapt

```sh
python3 -S -m quantum_ruler order-plan
python3 -S -m quantum_ruler order-plan --target .78 .66 .80 --tangent 1
python3 -S -m quantum_ruler analyze examples/order-counts.json
python3 -S -m quantum_ruler verify examples/order-counts.json reports/order-counts.json
python3 -m unittest tests.test_order_counts -v
```

To run `qr-order-counts/1` on another acquisition, save all three actual joint counts and fixed trial totals with the actual predeclared configuration, provenance and assumptions. Report a failed score as unresolved. Use independent future data if the plan was adapted to a pilot. The miss budget controls planning and the conflict diagnostic. It does not assert that the target rates were reached.
