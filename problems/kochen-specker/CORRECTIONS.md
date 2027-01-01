# Two mistaken exclusions in the historical graph library

Two of the 933 entries of the [historical file of purported obstructions](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/graphs/min-unemb-fd3.g6) have exact real representations. Both admit a colouring. They cannot serve as forbidden subgraphs in a search for real ray systems.

**The historical list of 12,339 candidates still passes.** Just five of the remaining valid exclusions suffice. This audit treats the files at the linked commit. Later corrections may change the row numbers.

## Two checkable examples

Count file rows from 1, graph vertices from 0. The [first record](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/graphs/class/4d6051503f503f5f40443f59434c42513f.json) classifies row 622 as impossible by quantifier elimination. The [second](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/graphs/class/4d3f43476044434753406a3f605f77405f.json) does the same for row 713.

Put $s=\sqrt6$. Each table entry is an unnormalised direction vector in ordinary Cartesian coordinates. Signs of whole vectors and their lengths do not matter.

| Vertex | Row 622 | Row 713 |
|---:|---|---|
|0|$(5s,-3s,5)$|$(1,0,0)$|
|1|$(1,-5,-4s)$|$(1,0,-2)$|
|2|$(1,0,0)$|$(1,0,-5+2s)$|
|3|$(0,2s,5)$|$(1,-5,-2)$|
|4|$(s,s,-1)$|$(1,1,-2)$|
|5|$(5,5,-2s)$|$(1,-1,0)$|
|6|$(0,1,0)$|$(5,1,0)$|
|7|$(1,1,2s)$|$(1,-5,5+2s)$|
|8|$(5,1,0)$|$(2,2,1)$|
|9|$(1,5,2s)$|$(5-2s,2,1)$|
|10|$(0,0,1)$|$(0,1,-2)$|
|11|$(2s,0,-1)$|$(2,0,1)$|
|12|$(1,-5,2s)$|$(0,0,1)$|
|13|$(1,-1,0)$|$(0,1,0)$|

For example, the dot product of rays 0 and 1 in row 622 is $5s+15s-20s=0$. In row 713 the third components of 2 and 7 multiply to $-25+4s^2=-1$, cancelling the first components. To check every equality just reduce $s^2$ to 6. A number $a+bs$ with integer coefficients vanishes exactly when both coefficients vanish.

The [short checker](tools/legacy.py) does this on all 91 pairs of each example. It also tests all pairs for proportionality and writes the actual orthogonality graph back to graph6. These outputs match the original file byte for byte on the two rows.

~~~text
622  M`QP?P?_@D?YCLBQ?   14 rays   23 pairs   3 bases
713  M?CG`DCGS@j?`_w@_   14 rays   23 pairs   4 bases
~~~

Marking vertices $\{2,4,9\}$ for 622 and $\{0,1,2,3\}$ for 713 meets every basis exactly once and never marks perpendicular rays together.

## How the solutions were found

Start two perpendicular vertices on coordinate axes. If a vertex has two assigned neighbours, the direction of their cross product determines it. With one assigned neighbour, one real parameter describes its direction in the perpendicular plane. Such a parametrisation can be tried in different orders.

For 713, starting with vertices 0 and 13, the remaining condition, after removing nonzero factors, becomes

```math
 a^4+a^2c^2-a^2c-c=0 .
```

Putting $a=1/2$ gives $4c^2-20c+1=0$, so take $c=5/2-s$. The third free parameter can be 1. For 622, starting with vertices 2 and 6, one remaining factor is

```math
 a^4+a^2 b^2+a^2 c^2+a^2c+a^2+b^2c+b^2+2c^2 .
```

Putting $a=1,c=-5$ reduces it to $72-3b^2$, so $b=2s$ works. The coordinate tables are self-contained proofs independent of these derivations.

The [second checker](tools/history.py) also evaluates the cross product expressions and the predicates inside both archived REDUCE scripts. It uses the listed vectors corresponding to the four free directions of each script. The first two directions are perpendicular. A proper rotation and individual rescalings put them in the prescribed gauge. Every nested cross product changes by the same rotation and a nonzero scalar, so zero tests can be done in the original frame. The fixed zero coordinate in each script is checked by a dot product with the appropriate axis. For each record, all 68 asserted nonzero cross products and both zero dot products check. The archived conclusion fails even on its own recorded conditions. This does not identify which step of the old processing produced the error.

## What depends on the bad rows?

The [old candidate check](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/code/comp3.py) looks for an injection of the vertices of any listed forbidden graph into a candidate that preserves all edges. That suffices because the real impossibility proofs allow additional perpendicular pairs. In the [12,339 stored graphs](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/graphs/candidates.g6) there are at least 7 examples containing row 622 and at least 3,435 containing row 713. Containment alone does not show that the search relied on the false conclusion.

I searched again with the two rows disabled. These are counts of the particular valid witnesses used, one per candidate.

| Valid row | Candidates it certifies |
|---:|---:|
|1|12,263|
|2|58|
|4|1|
|5|14|
|9|3|
|**Total**|**12,339**|

The [explicit maps](cert/library/legacy-maps.txt) have the candidate row, obstruction row, then image vertex numbers. Negative candidate indices record additional occurrences of the disputed graphs. All five valid obstructions have [integer product certificates](GEOMETRY.md). The checker verifies the proofs and injections directly without running the subgraph finder. It separately checks the [four additional 20-vertex graphs reported in December](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/robot-research/writeup/literature.md#where-the-literature-and-our-notes-disagree), each by row 1.

The [same replay](CHECKS.md#check-history-latest) locates the embeddable pattern 713 in rows 40 and 363 of the order-27 candidate file. Both larger graphs have their own [geometric exclusions](GEOMETRY.md). Containing pattern 713 is insufficient by itself.

This conclusion is about the listed candidates. It cannot establish that an enumeration omitted no other graph. The [Li–Ganesh 1,107-record library](https://github.com/BrianLi009/KS24/blob/88c9702a0ca0af7f1a68601b3df40474f6854318/data/obstructions/libstarstar.txt) is a different input. All its records have separate valid real exclusions in this audit. No inference about an unavailable pruning library follows simply from its size or name.

~~~sh
python3 -B tools/history.py
python3 -B tools/catalogue.py
python3 -B tools/lib_check.py cert/library/all.jsonl 4260
~~~
