# An independent check of the four-root transition

Run `python3 -BO replay.py` here. The checker reads the goal and answer, recomputes interval enclosures with integer square roots and rational arithmetic, and rejects three altered answers. No general root finder, Taylor logarithm, optimization program or external package is needed.

The entries of `split` correspond to the roots in decreasing order. Each quantity in `at_15` and `at_17` divides by `scale`. They bound the triangular cost, including at 15 where that cost loses. The checker proves the inequalities in the five-point reduction, isolates the critical point in every interior gap and bounds the two outside endpoints. The proof that these finite inequalities settle all odd powers uses symmetry, the degree constraint and monotonicity on adding one copy to each factor. Those implications are mathematical arguments in the article.

The [goal](objective.md), [response](answer.json) and [configuration](project.json) also support a local Z-Factor record. This optional record verifies the same finite comparisons. It does not assess the general theorem, novelty or hardware performance. With Z-Factor installed, set `ZF` to the directory containing its `research` launcher and `RUN` to a fresh destination outside this source folder.

~~~sh
"$ZF/research" --record answer.json --goal-file objective.md --config project.json --run "$RUN"
"$ZF/research" --trace "$RUN"
~~~

[figures.py](figures.py) regenerates the first two TikZ figures. The curve is sampled for display. Its peak annotations are rounded from interval enclosures. From this directory `python3 -BO figures.py --check ../../paper/powers.tex` compares those figures byte for byte with the manuscript. The third figure uses the trial counts in the [power](../../powers/certified.csv) and [Gaussian](../../reflection/certified.csv) tables.
