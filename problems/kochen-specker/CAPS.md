# Using the sharp probability to exclude actual graphs

The [cap rule](https://github.com/bwesterb/ks/blob/b7138762ce4d7dfaf2d4d3cabce9f4bd8969db2c/robot-research/notebook/36-the-cap-rule.md) gives a way to exclude a graph by a short list of events. With the [two sharp constants](SHARES.md), the resulting certificates need only integers. The [next round](https://github.com/bwesterb/ks/blob/db234e827acddcbf0e9c353fa818143315da406a/robot-research/notebook/37-squeezing.md) reports a reduction to one angle and a numerical enclosure at 0.0226. The slice argument here leads to the cubic and an exact extremal configuration.

## A certificate for one graph

Think of a graph as a set of **required** perpendicularities. A representation may have more. Choose a vertex $v$. For any independent set $D$ containing $v$, say an event occurs if

* none of a given triangle $F$ belongs to $D$, and
* a specified set $Y$ of zero, one or two neighbours of $F$ is contained in $D$.

The neighbours must be outside the triangle. For two, they must touch distinct members. Assign nonnegative integer weights to such events. Check that the sum of occurring weights is at least $m>0$ for every independent set containing $v$.

Suppose the graph has a real representation. Choose $D$ using the 45-degree rule. The total weight is nonnegative everywhere and at least $m$ whenever $v$ is selected, which happens with probability $1-1/\sqrt2$. Each event's probability is at most its corresponding entry below.

| Size of $Y$ | Upper bound in millionths | Reason |
|---:|---:|---|
|0|121,321|The three disjoint caps together have probability $3(1-1/\sqrt2)$.|
|1|50,715|The one-neighbour bound $k$.|
|2|22,378|The two-neighbour bound $h$.|

Thus if the sum of the weights times these integer costs is below $292893m$, we have a contradiction. The use of all independent sets allows any graph with additional perpendicularities to be excluded as well.

## What passed

The [search](src/paid.cpp) uses linear programming to find good weights. Only their exported integer values matter. The [independent verifier](tools/capcheck.py) reads the original graph6 rows, reconstructs each event and enumerates independent sets by including or skipping an available vertex. It also checks the three rational bounds.

* For the [nine hard graphs](https://github.com/bwesterb/ks/blob/b7138762ce4d7dfaf2d4d3cabce9f4bd8969db2c/robot-research/experiments/pattern-rule/cap-hard.g6) the [weights](cert/caps/nine.jsonl) passed on 76,357 independent sets. All nine graphs have 29 vertices, with three each at 11, 12 and 13 bases.
* For the [first 39 records of the earlier comparison](https://github.com/bwesterb/ks/blob/b7138762ce4d7dfaf2d4d3cabce9f4bd8969db2c/robot-research/experiments/pattern-rule/three-numbers.g6), all with 11 bases, the [weights](cert/caps/thirtynine.jsonl) passed on 262,532 independent sets. The final two rows are controls and are outside this exclusion.

* The [graph in the correction to Round 37](https://github.com/bwesterb/ks/blob/d4b6460fd23284cdc52023e3ddb0b7b0a50c7c74/robot-research/experiments/pattern-rule/two-branches.g6) also passes with exactly one single-neighbour event and ten two-neighbour events. The [certificate](cert/caps/shared.jsonl) uses vertex 12 and passes on all 19,887 independent sets containing it. The [corrected question](https://github.com/bwesterb/ks/blob/d4b6460fd23284cdc52023e3ddb0b7b0a50c7c74/robot-research/notebook/37-squeezing.md) asks if this always works for a particular eleven-basis pattern. That remains open.

For example, in the first hard graph every independent set containing vertex 2 triggers at least one event in the first certificate. There is one one-neighbour event and ten two-neighbour events, all of weight one. Their total cost is $50715+10\cdot22378=274495<292893$. This is a check on the specified graph, with no assertion that such a list exists for every uncolourable graph.

Each line of a certificate contains the one-based record number, the zero-based vertex $v$, the required weight $m$, and a list of triples giving $F,Y$ as bit masks followed by the weight. The [run log](CHECKS.md#check-cap-new) gives the independent-set counts and costs for all rows. Supply the three linked graph files unchanged in `scratch` using their original filenames. The checker verifies their SHA-256 hashes.

~~~sh
python3 -B tools/shares.py
python3 -B tools/lens.py
python3 -B tools/capcheck.py
~~~
