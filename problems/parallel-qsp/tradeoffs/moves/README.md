# How many common roots must move in a balanced factorization?

[Paper](moves.pdf) · [LaTeX and programs](arxiv/moves.tar.gz) · [Move calculator](software/budget.py) · [Sample output](cases/prefix.json)

A polynomial and its two equal-degree factors can reach their maxima at different points of $[-1,1]$. The **cost** is the product of the two maximum absolute values divided by the maximum absolute value of the full polynomial. Its minimum possible value is one. This happens when one point maximizes both factors.

Suppose the polynomial is $B^2Q$. Start with one copy of $B$ on each side. A move sends one occurrence of a root of $B$ to the other side. The roots of $Q$ may be assigned freely. The final degrees must agree. Write $K_E$ for the best cost with at most $E$ moves, counting repeated roots separately.

For a small example, take $B=x+3$ and $Q=(x+1)(x-1/2)$. The factors $B(x)(x+1)$ and $B(x)(x-1/2)$ have maxima of their absolute values equal to 8 and 3. The full product has maximum 16, so the cost is $3/2$. One move gives the factors $B^2$ and $Q$, both largest at $x=1$. The cost drops to one. Figure 1 shows all four curves.

## What is proved

**One input for every budget.** For each positive integer $M$ and $0<\eta\le10^{-6}$, Theorem 1.1 constructs a common polynomial $B$ and $M$ pairs of roots in $Q$. Within each pair, the separation is at most $\eta$ times the distance of the first root from the interval. On that same input, as $M/(E+1)$ tends to infinity,

$$
\log K_E=\Theta\!\left(\eta\log\frac{M}{E+1}\right).
$$

The constants hold even when the separation parameter tends to zero. The minimum number of moves that achieves cost one is between $2^{-83/3}M$ and $12M$. The lower constant is very small. The bounds leave room for different behavior at a specified budget proportional to $M$.

**Many factors.** Theorem 1.2 proves the existence of an assignment of $M$ groups of $k$ nearby roots, one per group to each row. Relative to sharing their log moduli equally, the added log cost is at most $Ck\eta\log(2M)$. A separate family with one prescribed copy of $B$ per row requires this order of cost, even allowing other allocations of the nearby roots. On those same inputs, the free optimum is exactly one at every width $k\ge2$.

Both constructions have degree per row at most $2^{32}M^{17}$. Corollary 8.1 gives examples at any prescribed degree $q\ge 2^{33}$ with $M=\lfloor(q/2^{33})^{1/17}\rfloor$. For rational $\eta$ the pair coordinates and the coefficients of $B$ can be rational. The roots of $B$ may be irrational.

The cost concerns a restriction on the assignment of roots. It contributes to a sufficient measurement budget in a direct parallel quantum signal processing protocol. The results leave open the sharp exponent for arbitrary unrestricted inputs and do not imply a lower bound on the number of measurements in a general quantum algorithm.

## Compute a move schedule

Run these commands with Python 3.12 and the standard library from this directory or from `anc/` in the expanded source archive.

~~~sh
python3 -BSO software/budget.py 255 1000 --table
python3 -BSO software/budget.py 255 3032
python3 -BSO software/budget.py 1099511627775 4 --eta 1/67108864
~~~

The first argument is $M$, the second is the nonnegative integer budget $E$. The optional positive rational `--eta` defaults to $1/1000000$. The `--table` switch prints the number of moves in our construction for each possible number of corrected levels.

For $M=255$ the tree has eight levels. With 1,000 moves, the rule corrects the first five levels using 724 moves. The sixth level would raise the total to 1,236. The rational upper bound on $\log K_E$ here is $0.00000153000000022$ and the lower bound is zero. Moving 3,032 occurrences suffices for exact cost one. Table 1 reports the entire schedule.

| Levels corrected | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Moves used | 0 | 36 | 100 | 212 | 404 | 724 | 1,236 | 2,004 | 3,032 |

The schedule and `row_degree` refer to the two-factor construction of Theorem 1.1 before adding extra roots to meet a prescribed degree. The example has degree per row above $10^{45}$. The calculator works with the formulas for the degrees and the roots to move. It needs neither dense coefficients of $B$ nor numerical root finding. Its move counts are sufficient and can exceed the optimal counts.

All logarithms of costs are natural. The two bounds in the output are exact rational strings. A value of zero for the upper bound means the factors can be made to peak together. The lower estimate uses the zero-move bound and the largest usable height in Lemma 7.1. A `stationary_height` of zero means the latter test is inconclusive. The upper estimate uses the remaining levels in Section 8.3. If the lower estimate is zero and the upper is positive, the result leaves exact attainability unresolved at that budget. The third command shows a positive lower bound even with some moves allowed.

Use ordinary integer parameters for the calculator. Very large decimal integers, including an output degree exceeding the interpreter's integer-to-string limit, may produce a diagnostic instead of a record. The standard Python 3.12 limit is 4,300 decimal digits. A diagnostic certifies nothing. The demonstration is specialized to this family and accepts no external polynomial coefficients.

## Reproduce the finite checks

~~~sh
python3 -BSO software/check_budget.py
python3 -BSO software/move_checks.py
python3 -BSO software/width_check.py
~~~

- [Budget checks](software/check_budget.py) verify the toy example by exact quadratic extrema, test the numerical margins of the stationary-point proof, compare the printed table against direct sums and check 4,532 cases on both sides of budget thresholds. Ten invalid arguments must be rejected.
- [Two-factor checks](software/move_checks.py) verify all 131,840 correction prefixes through depth 512, evaluate 208 calibrated contacts and 24 further contacts at small separations, and test 6,456 signed allocations using rigorous intervals for the logarithms. Some stress tests use auxiliary moved roots that are deliberately very close to a comparison point.
- [Width checks](software/width_check.py) test 94,030 rows. For $1\le M\le7$ these include every distribution of $M$ choices among the $2M$ indexed entries. The remaining cases use selected and seeded samples. The program also checks 4,108 recursion budgets and 9,901 dimension inequalities for the rounding step.

The programs use integer and rational arithmetic. They check selected calculations. Continuous control between the contact points, simultaneous guarantees for all budgets and the general rounding argument are mathematical proofs in the paper. The package makes no claim of formal verification.

## Reading and building the paper

The [common-weight paper](https://github.com/nazeeh111/open-physics/blob/85c68fbc2eeebde7daf4cd489acc358084612381/problems/parallel-qsp/tradeoffs/weight/weight.pdf) treats the earlier two-row problem. Here Section 2 proves the bound for many factors. Sections 3 and 4 develop the tree estimate and a polynomial with prescribed peaks. Section 5 proves the matching example at every width. Sections 6 and 7 show that too few moved roots cannot cancel all the local peaks. Section 8 gives an explicit repair.

After extracting the source archive, run pdfLaTeX on `moves.tex` three times from the archive root with shell escape disabled. It needs no online assets. The figures are TikZ drawings. The programs and this guide are in `anc/`. In the repository, `python3 -BSO build.py --write` builds the archive and compares two clean compilations before writing the PDF. Run `python3 -BSO build.py --match` to compare against the released PDF on the same TeX distribution.
