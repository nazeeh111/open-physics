# Prove the best split using two interior points

[Paper](../paper/probes.pdf) · [LaTeX](../paper/probes.tex) · [Source package](../paper/arxiv/probes.tar.gz) · [All 14 results](windows.csv) · [Baseline comparisons](compare/comparison.csv) · [Lean](../lean/PQSP/Probes.lean)

The smallest example has more than 56 billion billion labelled splits up to exchange. Its [280-byte proof](examples/peak-7.proof.json) and [input](examples/peak-7.json) are enough to verify a global optimum. The program compares every possible split at two points, without listing those splits. It checks the winning factors and the whole polynomial over the entire interval.

## Try the reader

Run from this directory with Python 3.12 and the standard library.

~~~sh
python3 -BSO ../software/probe_check.py examples/peak-7.json examples/peak-7.proof.json
python3 -BSO ../software/probe_check.py examples/move-7.json examples/move-7.proof.json
~~~

The two hexadecimal integers in `squared` give the numerator and denominator of the optimal **squared** amplitude cost. The reader reports 12 closed intervals and maximum degree 10 in each check. For familiar decimals see [windows.csv](windows.csv). At response degree 140 the two costs lie between 1.14869805 and 1.14869811.

## Find a split and check it again

~~~sh
out=$(mktemp -d)
python3 -BSO ../software/probe_filters.py 7 "$out/input.json" --shift
python3 -BSO ../software/probe_split.py "$out/input.json" "$out/proof.json" --points -3/4 3/4 --base 4 --power 5
python3 -BSO ../software/probe_split.py "$out/input.json" "$out/proof.json" --resume
python3 -BSO ../software/probe_check.py "$out/input.json" "$out/proof.json"
~~~

The defaults are those two probes, base 4 and power 5. A completed proof is checked before reuse, including its input and parameters. Publication uses a temporary file and an exclusive link. Rerunning an interrupted batch reuses completed examples. A failed search exits with status 3 and leaves existing proofs alone. This is a sufficient certificate search. Use the [general solver](../tradeoffs/factor/) or [branching count method](../lift/) if the two probes fail.

Each input has `"k":2` and a list `types`. A triple `[a,h,m]` represents `m` copies of $(x-a)^2+h$. Here $h$ is the **squared** imaginary part. Use JSON integers or quoted rational strings for the first two entries and a positive integer for the count. The reader supports even amplitude degrees through 100,000 on trusted local inputs. The two factors take exactly half each. The `take` counts and their complements give the factors. Use the linear root $a+i\sqrt h$ for each copy, and divide one resulting polynomial by the square root of the maximum of the full raw product of quadratics.

The `scores` are arbitrary integer hints, one per type. The constructor tries odd integers by default. With a supplied list file, use `--scores FILE`. The verifier uses the greatest common divisor of differences to determine the first admissible score at or above half the total. The certificate includes the method, probe coordinates and packet counts. The product method charges each favorable residual once per occurrence. The remainder method keeps the cheapest reachable price at each score remainder. There is no assumption that a score approximates a logarithm well.

The interval proof splits at the probe midpoint and at the probes. Packet counts split repeated types into a common factor and individual quadratics. The arithmetic mean of normalized packets bounds their geometric mean. The reader checks the resulting low-degree inequality in the Bernstein basis with up to ten bisection levels per initial interval. A single packet checks the entire product. There are practical limits on the search and proof format, including 96 common quadratics per packet, power at most 256 and absolute score at most 100,000. See [the reader](../software/probe_check.py) for the tests.

## Two-point brackets when exactness fails

[probe_bracket.py](../software/probe_bracket.py) implements the larger-table approximation theorem. Supply a list of positive rational evaluation ratios, one per occurrence. It gives a lower bound and a feasible upper bound on the minimum of the larger of the two row ratios. It uses a separate count-and-score replay, including on the serialized answer.

~~~sh
printf '%s\n' '["1/4","7/5","2/3","5/8","17/7",2]' > "$out/ratios.json"
python3 -BSO ../software/probe_bracket.py "$out/ratios.json" --delta 1/100
~~~

Here both ends equal $17/20$. The result applies to the two crossed tests only. Converting it to a global minimum requires additional maximum information. The paper gives an example where even the best probe pair leaves a gap. The table budget can be increased with `--limit`.

## Reproduce the comparisons

~~~sh
python3 -BSO ../software/test_probe.py -v
python3 -BSO check.py --local
python3 -BSO ../software/probe_bench.py .
python3 -BSO ../software/probe_compare.py .. examples compare
~~~

The last two commands can take several minutes. They verify the stored CSV files. To reconstruct the same families and competitors in a new location, including the polynomials, run

~~~sh
python3 -BSO ../software/probe_bench.py "$out/new" --build
python3 -BSO ../software/probe_compare.py .. "$out/new/examples" "$out/new/compare" --build
~~~

The [second reader](check.py) uses the exact fifth-root floors, a lower bound from the cheapest necessary changes and the arithmetic mean constraint. It imports no constructor, price reader or approximation module. It takes the elementary gate inequality as an analytic input. The [objective](objective.md), [answer](answer.json) and [configuration](project.json) allow this finite check to be recorded and retested with Z-Factor.

The large-table comparison reuses the exact [endpoint arithmetic](../software/ratio_check.py) in scaled coordinates. Its original endpoint localization condition does not apply. The extra interval proof here supplies that step for the submitted row only. The other competitors are the [polished and cyclic assignments](../tradeoffs/factor/POLISH.md) at 32 bits on the first two sizes, and [eight count cuts](../software/lift_split.py) at 28 bits on the first. The files in [compare](compare/) are sufficient to replay these comparisons. Blank CSV cells mark runs outside this comparison.

## What the trial counts mean

The trace weights each eigenvalue by its contribution to purity. The window approximates a Gaussian in squared eigenvalue centered at $3/4$ in the physical variable. At degree 10,220 the uniform error is below 0.007438. For a fixed response and independent ideal observations of magnitude at most $A$, we compare the sufficient rule $\lceil 73780 A^2\rceil$ at sampling error 0.01 and failure probability 0.05. Add the uniform error for the Gaussian target.

At degree 140 on the first list, cyclic assignment gives 389,414 trials. The optimum and the polished split both give 128,459 after rounding. Exact signed sums of products of squared Chebyshev polynomials require a prescription of at least 205,484 under the charged-coefficient rule. Allowing one serial term of degree 35 as well gives an exact representation with a bound of 73,781. The mixed bound follows from a serial prefix and a Chebyshev tail, as derived in Section 5. These are range-based comparisons under stated implementation assumptions. They are neither hardware timings nor lower limits on quantum estimation.
