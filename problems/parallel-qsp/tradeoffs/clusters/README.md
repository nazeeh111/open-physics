# Optimal polynomial factorization at four root locations

For one polynomial with 300 million real roots, counting repetitions, the verifier proves optimality by checking the norms of just **23 polynomials**. The key is that only three roots lie outside two locations. With three slots and the same degree in each, a cyclic split costs about $3.20\times 10^{13}$. A certified optimum costs about $18.02444$.

The paper also considers moving complex roots. The software here takes **real rational sites and positive integer counts**. It works directly with counts, without expanding coefficients or listing individual copies.

## Reproduce the two large examples

Use Python 3.12 with the standard library. Work in this directory in the checkout or in `anc/` after unpacking the source archive.

```sh
out=$(mktemp -d)
python3 -BSO software/cluster_solve.py cases/endpoint.json "$out/endpoint.json" --search --plans cases/endpoint.plans.json
python3 -BSO software/cluster_check.py cases/endpoint.json "$out/endpoint.json" --require-exact --plans cases/endpoint.plans.json
python3 -BSO software/cluster_solve.py cases/tree.json "$out/tree.json" --search --plans cases/tree.plans.json
python3 -BSO software/cluster_check.py cases/tree.json "$out/tree.json" --require-exact --plans cases/tree.plans.json
```

To check the supplied answers directly, substitute `cases/endpoint.proof.json` and `cases/tree.proof.json` for the two generated output paths in the checker commands. The solver requires fresh paths.

The comparison below uses $\log K / \log n$, the log cost divided by the log of the amplitude degree. Smaller is better. These are finite examples.

| Amplitude degree | Slots | Cyclic | First trial | Second trial | Certified minimum |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 300,000,000 | 3 | 1.593074 | 1.017914 | 0.637401 | 0.148147 |
| 65,536 | 4 | 1.302929 | 1.215240 | 0.774100 | 0.774100 |

In the first example the first two trials keep both endpoint types in the same slot at least once. The optimizer puts them in disjoint slots. In the second example the first trial gives each slot eight roots from the right pair of sites. The second gives them 9, 9, 7 and 7. In both trials we use the best position of the root at 1. See the [first plans](cases/endpoint.plans.json) and [second plans](cases/tree.plans.json).

## Enter another polynomial

```json
{"k":2,"q":2,"sites":[[-1,1],[1,1],["-3/2",1],["1/7",1]]}
```

Each site is a pair `[root, count]`. Combine coincident roots. An integer or a quoted fraction or decimal specifies an exact rational. The counts must sum to $n=kq$, with $k\ge2$ slots of degree $q\ge1$. Real roots may lie outside the interval.

For sites $z_i$ with counts $m_i$, the monic input is $P(x)=\prod_i(x-z_i)^{m_i}$. The corresponding normalized response is $|P(x)|^2/\|P\|_\infty^2$ on the real line, with the norm taken on $[-1,1]$. The checker reports the logarithm of the amplitude cost

$$
K=\frac{\prod_j \|P_j\|_\infty}{\|P\|_\infty}.
$$

Each row in `report.chosen.rows` lists the powers for one monic factor $P_j$ in input order. The rows preserve every root count. Put $F_1=P_1/\|P\|_\infty$ and $F_j=P_j$ for $j>1$. Then $\prod_j |F_j(x)|^2=|P(x)|^2/\|P\|_\infty^2$ for every real $x$. For individually normalized amplitudes divide each by its own norm and retain the multiplier $K^2$. The program outputs continuous log norm intervals for the chosen rows and the full input. A multiplier alone does not determine a measurement budget.

## Understand the certificate

- `cyclic` assigns roots in input order to slots in turn, continuing across sites. `rebalanced` keeps the assignments of all but the two most numerous sites up to a permutation of slots. The solver reallocates those two using sorted marginal costs. It breaks count ties by the order of sites. The checker verifies feasibility, the retained counts and the costs. It does not need to reconstruct the optimizer's choices.
- `--plans` requires a JSON object of named comparison matrices. Each name must contain a nonspace character, cannot start with `#` and cannot be `cyclic` or `rebalanced`. Each matrix must preserve the slot degrees and all root counts. Both programs reject `null`. Supplying the file to the checker requires an exact match of names and ordered matrices. Object key order and whitespace do not matter. An explicit `{}` forbids extra comparisons. Omitting the flag checks the recorded comparisons without requiring an external list.
- Without `--search`, the output describes feasible solutions. With `--search`, the program covers all assignments of the other sites up to slot permutations. For each such table the log norm in one slot is convex in the number of copies of one free site. Its successive increments are sorted. A slot exchange compares the removed and added increments. If none of these exchanges helps, the current split minimizes the total for that table.
- `report.minimum.exact_choice` means the chosen assignment is proved optimal. Its numerical cost may still need an interval. With `--require-search` the checker insists on the complete search certificate. With `--require-exact` it also insists that optimality be proved. A name such as `#3` denotes a zero-based index in `witness.search`.
- The displayed decimal endpoints round outward. For the minimum log cost, divide both integers under `minimum.dyadic.numerators` by two raised to `denominator_power`. The width is at most $2^{-70}$. When a comparison is unresolved, the checker subtracts the largest possible improvement per exchange times the maximum number of exchanges from the lower estimate for that table. A [deliberate near tie](cases/tie.json) has three sites separated by $10^{-61}$. It passes the search check and fails the stricter optimality check at the chosen precision.

```sh
python3 -BSO software/cluster_check.py cases/tie.json cases/tie.proof.json --require-search
```

The verifier has no dependency on the solver. The optimizer considers more rows than the verifier needs. The two programs share input parsing, dyadic logarithm arithmetic and report construction. The solver bisects each interval between occupied roots. The verifier checks each bracket separately using signs of the log derivative, with endpoint tests on the exterior intervals. It enumerates tables by distributing each site among labeled slots, independently of the solver's ordered recursion. Every exchange bound uses certified row norms.

The explicit search is limited to $k\le16$ and at most 100,000 labeled assignments before capacity checks, counted by the product of $\binom{m_i+k-1}{k-1}$ over the other sites. The two free counts are absent from this product. Many sites or slots may still be expensive. Arithmetic costs depend on input bit lengths and Python's integer conversion limits apply. The paper also describes how to compress empty slots. The code uses explicit slots.

## When two products tie

Consider four simple roots $-4,-1/4,-1/10,1$ and two quadratic factors. The three products of row norms are

$$
(11/2)(3/2)=(6)(11/8)=33/4,\qquad (25/4)(9/5)=45/4 .
$$

The full norm is $81/20$. One check is to write the polynomial in the degree-four Bernstein basis on $[-1,1]$. Its coefficients are $-81/20,99/80,15/8,-55/16,0$. The largest absolute coefficient is attained at the left endpoint. The minimum cost is therefore exactly $55/27$.

The checker detects rational gap maxima even between the points of the bisection grid. If $D$ clears the root denominators and a row has degree $m$, a rational critical point $x$ satisfies $mDx\in\mathbb Z$. The bracket contains at most one such candidate. The checker tests its derivative exactly. At a rational maximum the row norm is a product of positive rational numbers raised to integer powers. It tests equality of such products by [splitting common divisors](https://arxiv.org/abs/1304.5429), without expanding the powers. This handles the two ways to obtain $33/4$ above. An irrational stationary point or two very close unequal values can still leave the choice unresolved.

A second test checks equal maxima at both endpoints. For $M=3$ or $10^{240}$, the factors $(x-M)(x+1/M)$ and $(x+M)(x-1/M)$ each attain $M-1/M$ in magnitude at both ends of the interval. Their vertices are outside the interval. The two factors share a maximizing point, so $K=1$ exactly.

## Replay the study

```sh
python3 -BSO software/cluster_study.py
python3 -BSO software/cluster_tests.py
out=$(mktemp -d)
python3 -BSOu software/cluster_study.py --make --root "$out/cases"
python3 -BSOu software/cluster_study.py --make --root "$out/cases"
diff -qr cases "$out/cases"
```

The first command checks the supplied certificates and the [comparison table](cases/study.csv). The second checks both command-line programs, comparison-file binding and exact product identities. It also detects rational maxima between grid points and tests all 24 input orders for the four-site tie above and four perturbations. The generation commands write missing cases and recheck existing ones. A conflicting input or failed proof stops the run. The second pass exercises resumption.

For the eight small inputs an independent calculation bounds every one of 964 labeled count matrices using exact Bernstein subdivision. The [near-coincident example](cases/near.json) has other allocations within the precision of this separate calculation. The log norm checker uses exact cancellation at common peaks to resolve ties. For both large examples a separate 92-digit calculation checks the reported values. The study includes fourteen mutation tests and the extra near tie. The rigorous search certificates use integer arithmetic.

The method draws on [classical marginal allocation](https://doi.org/10.1287/opre.34.6.909), [selection from sorted lists](https://doi.org/10.4230/OASIcs.SOSA.2019.5) and [optimization with binary multiplicities](https://github.com/nazeeh111/open-physics/blob/63dd79dce1ae8645386202e8a32c1a692840fd06/problems/parallel-qsp/paper/quantitative.pdf).

## The count limit and the proofs

The paper gives the sharp power of the degree for four moving complex locations and analyzes a family with a cap on the imbalance between the two frequent counts. To reproduce the finite calculations in that last model, use

~~~sh
python3 -BSO software/overlap.py
python3 -BSO software/charts.py
python3 -BSu software/width_test.py
python3 -BSu software/phase_test.py
python3 -BSu software/period_test.py
~~~

The first program enumerates 4,242 tables of endpoint counts up to permutations, testing every one at all allowed budgets on a grid. Sorting the increments solves each table independently of the closed formula. The second program reconstructs six of the eight vector figures and compares them with the TeX in the archive. Graphical samples illustrate the estimates. They play no role in the norm certificates.

The last three checks run with assertions enabled. The width check compares the threshold estimates with an exact upper envelope of lines through 512 slots, then tests the cost at polynomial peaks numerically. The phase check compares the formula with all integer overlaps on a rational grid, checks the small modular table and samples the larger budgets. The period check tests the range of the bounded term in a rational version of the model and compares the approximation with numerical polynomial maxima. These numerical checks illustrate convergence. They do not certify an asymptotic error constant.

## When one exchange replaces 221,695 shifts

In Figure 5, keeping one copy of the root labelled B in each slot requires shifting 221,695 copies of another root to get the ratio down to 3. Putting both copies of B in the slot containing A brings the ratio below 2 with no such shift. The counts in the example are integers and the norm bounds cover the whole interval.

~~~sh
python3 -BSO software/collision_check.py
python3 -BSO software/collision_check.py --discover --j 16
~~~

The first command rechecks thresholds and global optima for eight inputs. The second reconstructs the choices for the figure by a binary search. Omit `--j 16` to repeat that search on all eight. The output includes certified intervals for the points used to draw the right panel. For a log interval labelled `* 10^-12`, multiply both endpoints by $10^{-12}$. The left panel plots the limiting cubic. The last figure in the paper illustrates a change of minimizer within a shrinking interval. Its curves are the explicit formulas from the proof.

## Formal coverage

The [transfer file](lean/Transfer.lean) proves the rounding bound for two peak costs, its sharpness, a three-peak estimate with ordered entries, and a profile comparison. The [marginal cost file](lean/Marginals.lean) proves discrete convexity of the log norm for complex polynomial rows, the exchange criterion, its error bound and supporting facts on prefix selection. The [overlap file](lean/Overlap.lean) proves the finite optimization, the overlap rule, grid and parity bounds, and the sharp threshold inequalities for a common imbalance cap. The three files have 17, 30 and 65 proved statements including auxiliaries. The analysis of moving peaks, the full complexity argument and the interval software are outside these formalizations.

With Lean 4.19.0 and [mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) on the import path, run

~~~sh
lean -j 1 lean/Transfer.lean
lean -j 1 lean/Marginals.lean
lean -j 1 lean/Overlap.lean
~~~

Run pdfLaTeX three times on the main source file clusters.tex from the top level of the extracted archive. In a checkout a matching TeX installation can also check both the archive and PDF with python3 -BSO build.py --match.
