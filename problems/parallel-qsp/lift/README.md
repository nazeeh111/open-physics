# When two sorts certify an optimal split

[Read the article](../paper/lift.pdf) · [LaTeX package](../paper/arxiv/lift.tar.gz) · [Optimal assignment in Lean](../lean/PQSP/Heat.lean)

This directory contains **20 exact minimizing allocations** for two balanced factors. The [16 heat filters](heat/heat.csv) have between 14 and 2,046 distinct nonreal roots. The [four smaller inputs](other) include endpoint zeros, interior maxima, odd degree, and a case outside the sufficient height condition.

For 2,046 roots there are $\binom{2046}{1023}/2$ splits up to exchanging the factors. For this family two ordered lists prove that none beats the given allocation.

## Check a result

Use Python 3.10 or later with its standard library. The archived checks ran with CPython 3.12.16. Start in this directory.

~~~sh
python3 -BSO ../software/lift_check.py heat/heat-1023-28.json heat/heat-1023-28.proof.json --exact --sector
python3 -BSO ../software/lift_check.py other/notch.json other/notch.proof.json --exact --sector
python3 -BSO ../software/lift_check.py other/stack.json other/stack.proof.json --exact
python3 -BSO ../software/lift_bench.py heat
~~~

The reader has no optimizer imports. The `--exact` option requires proof that the row minimizes the cost, allowing ties. The printed interval encloses the optimum even when the value itself is irrational. Without `--exact` a partially searched proof can pass. The additional `--sector` option requires certification of the height condition at the recorded value of $\theta$. That condition helps bound worst-case growth. It is independent of whether the given row is optimal.

The [stack example](other/stack.json) illustrates this distinction. It fails the height test at $\theta=1/2$ and attains cost one. The [window](other/window.json) is proportional to $x^8(1-x^2)^2$. Its whole norm is $16/729$, and a winning product of squared norms is $4/27$. Thus $K^2=27/4$. Its factors have different maximizing points. The [notch](other/notch.json) needs five binary splits to certify its allocation. The [mixed input](other/cross.json) has an exterior root and a nonreal root above the interval.

## Supply a filter

Use the same format as the [three-group test](../packets). Write `{"k":2,"types":[[0,0,4],[-1,0,1],[1,0,1]]}` for the window. Each distinct triple `[a,h,m]` denotes $m$ copies of $Q_i(x)=(x-a)^2+h$ with **squared** height $h\ge0$. Use integers and quoted fractions. The total multiplicity must be between 2 and 1,000,000. The size limit is a parsing check. Very large powers or many factors can still be expensive.

In the proof, `row[i]` gives the count assigned to the first factor. Use that many copies of $x-a_i-\mathrm i\sqrt{h_i}$, and assign the rest to the second factor. Divide either factor by the square root of the maximum of the full quadratic product on $[-1,1]$. The product of their squared moduli is then exactly the normalized response. The amplitude cost $K$ is the product of the separate uniform norms after that normalization.

~~~sh
out=$(mktemp -d)
python3 -BSO ../software/lift_split.py other/window.json "$out/checkpoint.json" --steps 1
python3 -BSO ../software/lift_split.py other/window.json "$out/checkpoint.json" --steps 21 --resume
python3 -BSO ../software/lift_check.py other/window.json "$out/checkpoint.json" --exact
python3 -BSO ../software/lift_bench.py "$out/heat" --build
~~~

Use an output outside tracked files. The default `--steps 0` computes the first two cases. Each additional step bisects a count range. Each saved checkpoint is verified, staged alongside the destination and read back. Resume requires the same input, `--bits` (default 32) and `--theta` (default `1/2`, use `3/5` for the heat cases). It carries forward the previous probe bounds and rejects a regression. Use a local filesystem with hard links and rename. On POSIX the directory needs to support advisory locks. On other platforms use one writer per output. No protection against an unrelated writer or power loss is assumed.

The search can run out of its subdivision budget. It can leave an interval even with every count fixed. A new run at higher precision or the [general solver](../software) can help. The sector test uses rational comparisons on either side of the exact transcendental threshold. It can answer `unknown`.

## Why the lower bound is cheap

Choose a group of root types. Every feasible assignment puts either at most $l$ members of that group in the first factor, or at most $\lfloor n/2\rfloor-l-1$ members of its complement there. In either class evaluate the first squared product at $s$ and the second at $t$. Start with mandatory counts and take the remaining copies in increasing order of $Q_i(s)/Q_i(t)$, respecting the one class limit. Every prefix contains the maximum possible number of accepted copies. This gives the minimum at the fixed probes, a lower bound on the true price of every row in that class.

Upper bounds come from complete interval covers. On each interval replace $x^2$ by its secant and apply the weighted arithmetic-geometric mean inequality to the resulting affine factors. A second application along a circle checks the root height condition. On a fully fixed box, direct point products permit zero values. Fixed boxes containing the candidate or its exact exchange need no numerical separation when certifying the row.

## What the heat comparison means

For the [degree-4092 response with larger drift](heat/heat-1023-28.json), the target is $\operatorname{tr}(\rho^2 \exp(-\tau(I-\rho^2)))$ with $1970.8512677\le\tau\le1970.8512678$. Its uniform approximation error and trace bias are at most 0.0001491430. The two direct amplitudes have degree 1023 each.

| Method | Sufficient ideal trials |
|---|---:|
| Alternate after sorting projections | 204,945 |
| Optimal direct split | 80,593 |
| Positive mixture of powers | 73,780 |

The rule is $\lceil73780 K^4\rceil$ for independent outcomes with mean equal to the polynomial trace and magnitude at most $K^2$. It gives sampling error 0.01 at confidence at least 95%. Add the bias separately. The mixture draws $x^{2j}$ with probability given by its nonnegative coefficient in the normalized response. Those coefficients sum to one. Every term fits the same per-thread degree cap by distributing at most 2,046 copies of $T_1^2$ between the two threads. See the [cosine study](../tones) for the reverse ordering against a class of mixtures.

The numbers concern an ideal observation bound. No hardware was run, and the comparison assumes implementation of the normalized amplitudes, including mixed parity where required. It gives no lower bound on general measurement complexity.

## Compare the solvers

~~~sh
out=$(mktemp -d)
python3 -BSO ../software/lift_compare.py .. heat "$out"
(cd ../software && python3 -BSO -m unittest test_lift -v)
~~~

For $m=7$ and both drifts, the new proofs are 306 bytes each. The general [half-product method](../joins) also proved both winners, using two cuts over 1,716 unordered partitions. Its files were 5,823 and 5,246 bytes and include coefficient-level root certificates. The new reader starts from exact root data. It does less verification work on the input. The [price solver](../tradeoffs/prices) and [box solver](../countcuts) also take root data. The comparison uses checkpoints at 20 price steps and 4,096 count steps. Both were partial at those budgets. These are different operations, so step counts do not measure relative speed.

All three other methods also certify both winners when run to completion. [The complete comparison proofs](comparison/) retain the root lists, coefficient inputs and all six independently checked runs. These use no timeouts or extrapolation. Replay the recorded files without invoking a producer.

~~~sh
python3 -BSO ../software/lift_compare.py .. heat comparison --check-only
~~~

| Spread | Ordered balanced rows | Half-product pairs | Count search actions | New sorted cases |
|---|---:|---:|---:|---:|
| Narrow | 3,432 | 2 | 10,503 | 2 |
| Wider | 3,432 | 2 | 7,335 | 2 |

Use a fresh directory to rerun generation, with `--finish` to continue the price and count checkpoints through completion. For a short check pass `--methods join`. Runtime and memory depend on the input.

[The Lean proof](../lean/PQSP/Heat.lean) establishes the two-factor minimum formula for any number of these pairs satisfying the threshold and balance hypotheses. It proves the bound over continuous norms on the interval. A certificate for an arbitrary input and the error estimate for a particular heat filter are separate computations.
