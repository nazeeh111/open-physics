# Nine roots and a late change of optimizer

For $T_9^{2p}$ take odd $p$ and give the larger degree to the first factor. The two candidate lists record its root count minus the second factor’s count in decreasing order of the roots.

| List | Differences | Winning odd powers |
| --- | --- | --- |
| A | $1,-1,1,-1,1,-1,1,-1,1$ | 1 through 2983 |
| B | $-1,3,-3,3,-3,3,-3,3,-1$ | 2985 onward |

The [paper](../../paper/mismatch.pdf) proves that any optimum with $p\ge3$ satisfies a bound on the sum of neighboring entries. For power one this is automatic. Given that bound, [check.py](check.py) enumerates 630 lists up to reversal and proves strict lower bounds for the other 628. It uses the signs of $T_9$ and $U_8=T'_9/9$ to enclose the roots and extrema. For each surviving list it bounds the separate maxima on every gap, including the outer endpoints. It uses integer arithmetic and outward rounding of products, independently of the logarithms and pruning in the [general reader for these powers](../../software/degree_check.py).

Adding one copy of $T_9$ to each factor cannot increase either maximum. The 14 intervals in the [answer](answer.json) compare one list at the lower endpoint with the other at the upper endpoint. A final comparison with a lower bound on the grid covers the infinite tail. These arguments establish the transition for all odd powers.

~~~sh
python3 -BO replay.py
python3 -BO weights.py
python3 -BO figures.py --check ../../paper/mismatch.tex
~~~

The first command checks the finite proof and rejects six altered answers. The second independently bounds the three multiplier values, the neighboring row, the small alternation tests, and the trial ceilings. The third checks all four diagrams. The first diagram uses the same certified continuous comparisons. The graph in the second illustrates a proved formula using a finite sample.

The optional local Z-Factor replay requires a separate installation. Set `ZF` to its launcher directory and `RUN` to a fresh path outside this folder. The record covers the [finite objective](objective.md). The analytic assumptions and the all-power implication are supplied by the article.

~~~sh
"$ZF/research" --record answer.json --goal-file objective.md --config project.json --run "$RUN"
"$ZF/research" --retest "$RUN" --all
"$ZF/research" --trace "$RUN"
~~~
