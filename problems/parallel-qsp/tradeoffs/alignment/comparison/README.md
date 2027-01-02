# Testing endpoint sorting against fourteen proven optima

The default allocation missed the minimum on **all fourteen inputs**. Its amplitude cost ranged from 3.03 to 36.76 times the optimum. Splitting the regular roots in reflected pairs instead brought every ratio below 1.0000002. Each improved value still lies strictly above the optimum.

These are two related families of filters with two factors and interior maxima. The improved rule uses the root inventory alone. The public certificates provide independent reference values after allocation. The observed relative error is specific to this suite.

## Reproduce the comparison

Keep this directory next to `algorithm/`. The examples require Python 3.12 and its standard library. From this directory run

```sh
python3 -BSO compare.py --case peak-7 --match
python3 -BSO compare.py --match
python3 -BSO exact.py
python3 -BSO family.py
python3 -BSO controls.py
```

The full run can take several minutes. Without `--match`, [compare.py](compare.py) still regenerates both assignments, recomputes all upper bounds and verifies every saved lower witness. The flag additionally searches for the witnesses afresh and checks that the records agree. No download, polynomial root finding or floating-point optimizer is involved.

* [results.csv](results.csv) gives outward intervals on the exact reference cost, the default cost and their ratio.
* [paired.csv](paired.csv) gives the corresponding intervals for the reflected pairs.
* [exact.csv](exact.csv) cross-checks both achieved costs by a second method. The score columns give the absolute integer score of the first packet using the public score scale. The trial columns evaluate the sufficient range prescription.
* [family.py](family.py) checks numerical constants in the score analysis and the score formulas on every supplied example.
* [controls.py](controls.py) rejects wrong heights, altered output, mismatched reference cases and layouts outside the domain of the alternative.

The following table summarizes the two variants at each degree. The response degree is twice the amplitude degree. Each factor takes one quarter of the response degree.

| Response degree | Optimal amplitude cost | Default cost | Default / optimum | Paired / optimum |
| ---: | ---: | ---: | ---: | ---: |
| 140 | 1.14870 | 3.48220 | 3.03143 | < 1.0000002 |
| 300 | 1.14870 | 6.06287 | 5.27803 | < 1.0000002 |
| 620 | 1.14870 | 13.92881 | 12.12574 | < 1.0000002 |
| 1,260 to 10,220 | 1.14870 | 42.22425 | 36.75835 | < 1.0000002 |

Values here are rounded. The CSV files carry the certified intervals.

## What is being checked

[The original study](https://github.com/nazeeh111/open-physics/blob/e953a79f710e4bfa72b161f3959cc9db4d69f3c4/problems/parallel-qsp/paper/probes.pdf) certifies global minima using two interior tests, integer scores and bounds on the continuous maxima. The [public reader](source/probe_check.py), 14 inputs and 14 proofs in [source/](source/) are byte copies from revision [e953a79f](https://github.com/nazeeh111/open-physics/tree/e953a79f710e4bfa72b161f3959cc9db4d69f3c4/problems/parallel-qsp). The originals are in [software/probe_check.py](https://github.com/nazeeh111/open-physics/blob/e953a79f710e4bfa72b161f3959cc9db4d69f3c4/problems/parallel-qsp/software/probe_check.py) and [probes/examples](https://github.com/nazeeh111/open-physics/tree/e953a79f710e4bfa72b161f3959cc9db4d69f3c4/problems/parallel-qsp/probes/examples). [source.txt](source.txt) records SHA-256 digests.

The input conversion renames `types` to `quadratics` and keeps the original order. In both schemas the second coordinate is the **squared** imaginary height. The checker compares the parsed inventories. The returned reference value is the exact rational minimum **squared** amplitude cost. The interval for the amplitude uses an integer square root with directed decimal rounding.

[The default sorter](../algorithm/endpoint.py) and [the reflected-pair rule](paired.py) use no scores, probes or other hints from either public proof. Separate records in [receipts/](receipts/) and [paired/](paired/) give the resulting count matrices and witnesses. The two assignments have identical nonregular prefixes. The regular fill differs. The [continuous checker](../algorithm/certify.py) certifies each submitted table at 32 bits and checks the cyclic nonregular prefixes. The comparison also reconstructs both deterministic allocations to check their provenance.

For the improved assignment the millionth-scale display is too coarse to distinguish its value from the minimum. We exponentiate the doubled log interval instead, with the rational exponential series through degree 32. On [0,1] twice the first omitted term bounds the tail. The independent check in [exact.py](exact.py) uses the public reader's Bernstein covers at the two peaks for **both** achieved allocations. It verifies that those exact prices lie inside the continuous log enclosures. The two methods certify the same costs.

## The reflected-pair alternative

For this rule the two packets must have equal numbers of regular places. Every regular entry must be a singleton with nonzero real part and have a unique regular partner with opposite real part and identical squared height. The code rejects unmatched inputs.

Keep the nonregular entries fixed. Visit reflected pairs in increasing order of squared endpoint ratio. Give one member to each packet. In the first packet put the new unfavorable vote at the end with the smaller accumulated regular vote, breaking ties toward the left. Reverse the assignment in the second packet. A rational product compares the two running sums of logarithms.

The two contributions to endpoint decay agree exactly on each pair. If the current absolute difference of regular votes is D and the next vote is v, the new difference is |D−v|. All regular votes are at most log 2, so the difference stays bounded by log 2. This preserves the regular estimates in the sorting argument. There is no general promise of a better cost. Outside a comparison suite, compare certified costs before changing the allocation.

## Interpreting trials

The [public study, Section 5](https://github.com/nazeeh111/open-physics/blob/e953a79f710e4bfa72b161f3959cc9db4d69f3c4/problems/parallel-qsp/paper/probes.pdf) uses the range prescription ⌈73780 K⁴⌉ for the direct two-factor implementation. It assumes independent ideal observations, sampling error 0.01 and failure probability 0.05. Under that prescription the optimum and the reflected-pair assignment both give 128,459 on every input. For the Gaussian target, add the specific polynomial approximation error separately. The prescription is sufficient and gives no lower bound on the number of measurements. Other representations can have different costs.
