# The cost of balancing repeated roots in polynomial factorization

Dividing every root count evenly can make a good factorization impossible. For a concrete example, split a polynomial of degree 32 among four factors of degree eight. It has eight copies of $0$, 21 copies of $a$ and three copies of $-1$, where $((1+a)/(1-a))^7=16$ and $0<a<1$.

At least one row of the allocation has no copy of $-1$. Each copy of $a$ in that row multiplies the cost by $16^{1/7}$. Ideally that row would take all eight zeros. Its fair share of zeros is only two.

| Largest permitted count deviation $D$ | Zeros in that row in our optimum | Minimum cost $K$ |
|---:|---:|---:|
| Less than $3/4$ | No feasible allocation | — |
| $3/4$ | 2 | $16^{6/7}$ |
| $1$ | 3 | $16^{5/7}$ |
| $6$ | 8 | $1$ |

## What is proved

An allocation groups the zeros of a monic degree-$kq$ polynomial $P$ into $k$ factors $P_j$ of degree $q$. The cost $K$ is the product of the factor norms divided by the norm of $P$, with every norm taken on $[-1,1]$. A radius $D$ allows each factor's count at each root location to differ from the site average by at most $D$. The paper distinguishes the constrained cost from its increase over the best unconstrained choice on the same input.

* Theorem 1.1 gives both worst log costs over feasible inputs with up to three distinct locations, allowing moving complex roots. The additive error is at most $Ck$ for an absolute constant. For example, at $k=3$ and $2/3\le D<1$, the worst cost grows as $q^{4/3}$, while the worst relative increase grows as $(q/\log q)^{4/3}$.
* Section 2 gives an exact constrained factorizer for an explicit family with unconstrained cost one. Every optimizer can be forced to have count deviation $(1-1/k)q$, the highest possible for any allocation.
* Sections 6 and 7 treat the regime where the extra loss from disallowing two high counts in one slot dominates the usual baseline. For sufficiently large $q$, the worst absolute cost is attained by a polynomial with four equal maxima in modulus. For even $k$ and $1/2\le D<1$, its exact cost is $((1+z)/(1-z))^{k/2}$, where $0<z<1$ solves $1-z^2=(q-1)^{q-1}z^{2q}/q^q$. The large-degree threshold is not explicit.
* Section 8 gives the next term in the relative log price when the advantage over the baseline diverges per slot. A greatest common divisor affects this term. The remainder is $o(k)$ on the log scale. A multiplicative equivalent follows at fixed width.
* Section 9 and the appendices study distinct roots labeled by group, motions that remove the loss, and the approximation error needed to change the number of roots in a group. The estimates with additive error $O(k)$ transfer to three groups of radius $O(1/q)$ on feasible inputs. Even a zero count deviation can have positive cost after the roots separate. An approximation that need not preserve the groups can behave differently.

In direct parallel quantum signal processing $K^2$ is a normalization multiplier, and a range-based sufficient trial budget contains $K^4$. These norm bounds alone give no lower limit on quantum sample counts.

## Try the exact example

Use Python 3.12 with its standard library from this directory or from `anc/` in the unpacked source archive. The two programs produce and verify a table for the family
$$
 P(x)=x^{rq}(x-a)^{(k-r)(q-1)}(x+1)^{k-r},
 \qquad ((1+a)/(1-a))^{q-1}=2q .
$$
They take the parameters $k,q,r,D$ in that order, where $k,q\ge2$ and $1\le r<k$. Supply a nonnegative integer, fraction or finite decimal for $D$.

~~~sh
python3 -BSO software/radius.py 4 8 1 1
python3 -BSO software/radius.py 4 8 1 1 | python3 -BSO software/radius_check.py 4 8 1 1 -
python3 -BSO software/radius_check.py 4 8 1 1 cases/exchange.json --bits 96
~~~

The [producer](software/radius.py) returns up to four records, even for multiplicities too large to expand. The [reader](software/radius_check.py) requires the externally specified parameters and has no dependency on the producer. It recomputes the lower bound, checks the inventory, tests all radii exactly and returns the normalized norms and costs. An infeasible instance uses an empty list and a verified lower bound on the radius. A missing or invalid proof gives an error.

### Reading the result

* A record gives `times` identical rows with `counts` equal to $(b,u,e)$ in the order $(0,a,-1)$. A normalized amplitude is $F(x)=x^b(x-a)^u(x+1)^e/((1-a)^u 2^e)$. Multiplying their squared moduli yields the normalized response identically.
* For each record, `at` gives a maximizing endpoint, and `norm_power` gives the exponent of $B=(2q)^{1/(q-1)}$ in the amplitude norm. The proof in Section 2 controls the whole interval. The `forced_count` is the total of these powers with repetitions. It attains an integer lower bound that applies even to allocations using more than four different rows.
* The `K_exponent`, `A_exponent` and `range_exponent` fields are rational pairs $[u,v]$. Raise the reported `base` $2q$ to $u/v$ to obtain $K$, $K^2$ and $K^4$, respectively. The field `log_K` encloses the natural log of $K$. Divide both displayed integer bounds by $2^{\text{power}}$ to read the interval. Its absolute width is at most $2^{-\text{bits}}$ with 1 to 4096 requested bits, by default 48.

These commands assume trusted problem sizes within the interpreter's integer conversion limits. The strong speedup for large $k,q$ uses repeated rows. An explicit list with $k$ entries may be much larger than the output.

## Reproduce the checks

~~~sh
python3 -BSO software/test_radius.py
python3 -BSO software/roots.py
python3 -BSO software/circles.py
python3 -BSO software/hinge.py
python3 -BSO software/prices.py
python3 -BSO software/peaks.py
python3 -BSO software/four_check.py
python3 -BSO software/extras.py
python3 -BSO software/difference.py
~~~

The tests need only the standard library and the files in this package.

| Program | What to expect |
|---|---|
| [test_radius.py](software/test_radius.py) | Replays the four displayed cases, including infeasibility, and a compressed instance with $k=q=10^{128}$ and $D=q/4$. It tests the grid formula, both finite-width curves in Figure 2, 200 further inputs, a separate log expansion and deliberately corrupted certificates. |
| [roots.py](software/roots.py) | Enumerates 23,509 tables for 135 three-site inventories and compares 2,563 optima or infeasibility decisions against the solver. Tests weighted prices, 35,799 partitions after independent moves, 646 further partitions for the counterexamples below, and the motion and contact formulas. |
| [circles.py](software/circles.py) | Verifies 1,789 whole-interval row norms from rational Bernstein coefficients, 46 group-radius minima, the geometric sufficient condition and selected margins in the final approximation proof. Its last two decimal values are for display only. |
| [hinge.py](software/hinge.py) | Checks 24,803 cyclic residue triples, 93,704 threshold cases, 1,406,272 candidate pairs on the equal-sum grids and 42 examples with exact costs. |
| [prices.py](software/prices.py) | Tests 6,391 residue pairs, 659,268 signed denominator cases, 203 exact unequal constructions, 429 paired witnesses and 870 power-of-two adjustments for growing width. |
| [peaks.py](software/peaks.py) | Encloses the four-peak symmetric examples from degree cap 2 to 1,024 and reproduces the rounded drawing coordinates for Figure 3. |
| [four_check.py](software/four_check.py) | Certifies 72 ordered branch values, with root errors below $10^{-26}$. It checks all six ordered pairs in the example $k=8$, $D=11/8$ at each of seven degree caps up to $10^{16}$. |
| [extras.py](software/extras.py) | Rejects eight corrupt proposals. It also checks the ordering comparison on 560 rational matrix tails and the expansion on the list of 72 cases. |
| [difference.py](software/difference.py) | Checks the contraction for differences of peak heights on 60 pairs and the ordered endpoint bound in 1,440 tests by rational bisection. |

The independent enumeration in `roots.py` does not assume the price formula when choosing the best table. It checks continuous norms by expanding the squared modulus and using nonnegative Bernstein coefficients, with exact subdivision when needed. For this purpose $a$ is exact at $q=2,4$. Otherwise the test rounds $B$ down to a rational that satisfies the endpoint inequality. This can change the cost per copy but leaves the minimizing count unchanged. For the interval returned by the reader, `test_radius.py` separately uses the positive-term expansion of $-\log(1-z)$ with $0\le z\le1/2$ after binary range reduction. The reader itself uses a different series.

### When a radius of zero costs more

The groups in Section 9 prescribe labels for nearby roots. For $k=2$, take the first group to be $\{-\tau,\tau\}$ and the second to consist of $2(q-1)$ imaginary roots between $i$ and $i(1+\tau)$, with $0<\tau\le1/4$. At $D=0$ each factor needs one real root. Their maxima occur at opposite ends, so the cost equals $(1+\tau)/(1-\tau)$. Keeping the real pair together gives unrestricted cost one. The [test](software/roots.py) checks all 636 partitions for $q=2,\dots,6$ with $\tau=1/(2q)$.

The same effect occurs with six **real, distinct roots**. Let $k=2$, $q=3$, $b=101/100$ and $z_s=(b^s-1)/(b^s+1)$. Use three groups with exponents $(-10,-9)$, $(-4,-3)$ and $(7,19)$. The disks of radius $0.031$ about $-0.074$, $-0.004$ and $0.065$ are disjoint and contain the respective pairs.

All six roots lie between $-0.1$ and $0.1$. Outside $[-1/2,1/2]$ every distance increases toward the nearer endpoint. Inside, each distance is at most $0.6$, while every endpoint distance is at least $0.9$. Thus the maximum of any triple occurs at an endpoint. Its ratio of values in modulus at $-1$ and $1$ is $b$ to the sum of its exponents. The six exponents sum to zero, so a partition with first triple sum $S$ has cost $b^{|S|}$. For the unrestricted split $(-10,-9,19)$ and $(-4,-3,7)$ both sums vanish. At $D=0$ each triple takes one exponent from each pair. The smallest possible $|S|$ is five. The test checks all ten partitions and all four feasible zero-radius choices using exact squared norms.

### Four equal peaks

Each entry of [points.json](cases/points.json) contains $k,q,r,s$ and three integers. Divide the latter by $2^{182}$ to recover the trial sites in increasing order. The associated weights per slot are $b,q-a-b,a$, with $a=r/k$ and $b=s/k$.

The [checker](software/four_check.py) uses rational arithmetic to enclose the two interior maxima by the quadratic equation for the derivative. The sum of the absolute differences of consecutive log heights bounds the error in the tested branch value by Proposition 7.3. This controls the value at the exact equal-peak configuration. The checker separately verifies strict dominance at the claimed mixed-row endpoints. A reversed pair with $a<b$ may test a pure row at the smaller endpoint value. Its recorded branch then gives a lower test only.

At $k=8,D=11/8,q=256$ the largest branch is $(r,s)=(3,1)$ with value in $[2.44190815562692599454,2.44190815562692599455]$ per slot. The constrained log cost of the corresponding equal-peak input is eight times this value. None of the finite checks determines a degree threshold for optimality over all inputs.

To regenerate the proposals, the solver uses decimal Newton steps on three adjacent differences of peak heights. Convergence is unnecessary for soundness because each proposal must pass the rational check. The rounded coordinates for Figure 3 are only for visualization.

~~~sh
python3 -BSO software/four_check.py --make | cmp - cases/points.json
python3 -BSO software/peaks.py --plot
~~~

The second command reproduces `peak-grid.tex` at the top level. In a checkout, the test in `peaks.py` compares it directly. In an extracted source archive the file is one directory above `anc/`.

## Lean coverage

With Lean 4.19.0 and [mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) on the import path, run

~~~sh
lean -j 1 lean/Radius.lean
~~~

The [formal file](lean/Radius.lean) uses namespace `RadiusPrice`. It imports the required mathlib modules. The 139 dependency reports use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

| Result | Main declarations |
|---|---|
| Feasibility with any finite list of multiplicities | `need_fraction`, `general_feasible` |
| Maximum deviation and unavoidable price | `universal_deviation`, `loss_lower` |
| A compressed attaining pattern via two quotient-and-remainder divisions | `allocation`, `allocation_exact`, `exact_count` |
| Canonical tuning, interval norm and endpoint maxima | `site_good`, `endpoint_factor`, `family_norm`, `exact_cost` |
| All monic complex factorizations in the example | `recover_table`, `cost_sets` |
| Attainment and exact constrained optimum | `complex_unit`, `complex_feasible`, `explicit_optimum`, `complex_price` |
| Sharp radius, normalized estimates and grid | `complex_radius`, `near_optimal`, `normalized_premium`, `envelope_witness`, `family_upper`, `family_grid` |

The formalization covers the exact family and the quantitative radius obstruction in Section 2. The remainder of the general upper estimates, the exact four-peak reduction, the relative next term and the approximation results use ordinary mathematical proofs. The Python reader and its arithmetic are outside the Lean development.

## Typesetting

Run pdfLaTeX three times on `radius.tex` in the top-level directory of the source archive. Figures are drawn in TeX. In a checkout the package can be rebuilt and checked on a matching TeX installation with

~~~sh
python3 -BSO build.py --match
~~~
