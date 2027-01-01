# At twenty rays the obstruction has just one shape

**Computer-assisted theorem.** Among sets of 20 distinct real rays in three dimensions in which a specified ray cannot be marked, there is just one, up to orthogonal transformations. It is the [example in the December search](https://github.com/bwesterb/ks/blob/059fe2580b754f2655e5fe9ece76b8d339e739ad/robot-research/experiments/minimal/set20.json). Its only permanently unmarked ray is 19 in the numbering of that file. Every other ray occurs in some but not all of its 21 colourings.

The [lower bound of 20](NEVER.md) concerns the impossibility of one mark. Here we characterize equality. In particular, two permanently unmarked rays, or one permanently marked ray in a colourable set, require at least **21 rays**. This is a different question from the minimum size of a KS set, in which there are no colourings at all.

## 1. Why the geometry is determined

First suppose a set has all the perpendicularities shown in the [20-ray example](tools/example20.py). Even if we allow additional perpendicularities, the following equations determine the entire set. Write numbers for representatives of rays. Take $0,1,2$ as the three unit coordinate axes. Rescaling gives

```math
\begin{array}{c|rrr@{\qquad}c|rrr}
3&0&1&a &4&0&-a&1\\
5&b&0&1 &6&1&0&-b\\
11&1&c&0 &12&-c&1&0
\end{array}
```

where $abc\ne0$ by distinctness from the axes. Two nonparallel rays determine their common perpendicular by a cross product. Thus $7=3\times11=(-ac,a,-1)$ and $9=5\times11=(-c,1,bc)$ as representatives. The edge $7\perp9$ gives

```math
                  bc=a(1+c^2)=r .
```

To avoid fractions, replace 5 and 6 by $(r,0,c)$ and $(c,0,-r)$, and recompute 9. Use the following cross products in order.

```math
\begin{array}{lll}
8=3\times 7,&10=5\times9,&13=4\times6,\\
14=4\times13,&15=6\times13,&16=12\times14,\\
17=3\times12,&18=14\times16,&19=8\times10.
\end{array}
```

The zero dot products of two more pairs now give

```math
\begin{aligned}
0=19\cdot15&=-c(a^2-c^2)\bigl(1+a^2(1+c^2)\bigr)(r^2+c^2),\\
0=16\cdot17&=-\bigl(a^4(1+c^2)^2+a^2c^4-c^2\bigr).
\end{aligned}
```

The first forces $a^2=c^2=x>0$. The second becomes $-x(x+1)(x^2+2x-1)=0$. Hence

```math
             x=\sqrt2-1,\qquad a=c=\sqrt{x},\qquad b=\sqrt2
```

after changes of axis signs. The first and third axis signs can set the signs of $c$ and $a$ independently. All the other rays have now been fixed.

The [polynomial check](tools/rigid20.py) multiplies out both identities and checks that every required edge is present. The [witness check](tools/never.py) verifies the full list of 38 perpendicular pairs and 11 bases in the degree-four number field. Consequently no extra perpendicularity is possible. In particular, rigidity holds for a partial graph already containing these edges.

## 2. Why there is no other graph

By [the strict lower bound](NEVER.md), any 20-ray counterexample to extending a prescribed mark $P$ is already minimal. Apply its reduction. Keep every basis away from $P$, all edges at $P$, and the remaining edges between vertices still eligible to be marked. The other 19 rays are covered by these bases. At least seven bases are needed simply to cover them.

| Bases away from $P$ | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Starting arrangements](RUN.md) | 3 | 43 | 443 | 835 | 491 | 84 | 6 |

The [independent trace reader](tools/zero.cpp) takes unordered multisets of components from the [inventory](CENSUS.md) and reconstructs all 1,905 starting arrangements. It checks the [same completion rules](NEVER.md#3-what-was-checked) as at 19. The [trace replay](CHECKS.md#check-read20) consumed 41,180,598 words, including 11,218,972 sign contradictions and 3,138,209 angle contradictions. No deletion shortcuts were used.

It produced 2,511 [rows](RUN.md). The [geometry reader](tools/eq20.py) matched the output byte for byte. The [proofs](cert/seed20/leaves.jsonl.xz) have the following outcomes.

| Outcome | Rows |
|---|---:|
| [Multiplication of path identities](GEOMETRY.md) gives a contradiction | 2,058 |
| Squared cosines have impossible intervals | 452 |
| Edges match the rigid example, with $P$ mapped to 19 | 1 |

The surviving row is **2,485**, from arrangement **1,678**. In order of its vertices, starting with $P$, its labels in the witness are

~~~text
19  2  0  1  11  12  3  4  7  9  8  5  6  10  13  14  15  16  18  17
~~~

Every emitted graph is allowed to acquire more edges. Section 1 is therefore needed even after this exact graph comparison.

## 3. The interval test in the second row

For every pair of unit representatives take $c_{ij}=(i\cdot j)^2$. Start with $0\le c_{ij}\le1$, equal to 1 on the diagonal and 0 on edges. Distinct rays require $c_{ij}<1$. Apply the [short contradiction bounds](NEVER.md#2-bounding-a-coordinate-by-a-short-contradiction) to **every** pair. For two, three, four or five forced steps the respective upper bounds used here are $1/9,1/5,3113/10000,49/100$. The checker obtains the step counts by a breadth-first search through sets of marks.

For any given ray the entries against a basis sum to one, and those against an orthogonal pair sum to at most one. There is a further relation on every path $p,q,r,s$ of distinct vertices with three perpendicularity edges. Taking $q,r$ as the first two axes gives

```math
 X=(1-Y)(1-Z)>0,\qquad X=c_{ps},\quad Y=c_{pr},\quad Z=c_{qs}.
```

Bound $X$ by multiplying the endpoint bounds on the right. To bound $Y$ use $Y=1-X/(1-Z)$, and similarly for $Z$. If the denominator interval reaches zero use the trivial lower bound of zero for the resulting variable. Intersect all resulting bounds. An empty interval, a lower bound of one for distinct rays or a zero upper bound on $X$ excludes the graph.

The [producer](src/seedbox.py) uses integer units of $1/90{,}000{,}000$. The [checker](tools/cosines.cpp) uses units ten times finer, rounds outwards and propagates in another order. Where supplied, a split at a rational threshold requires both closed halves to fail. The 452 graphs take 458 interval leaves in total.

## 4. Replay

Follow the [19-ray instructions](NEVER.md#5-upper-bound-and-replay) with the inventory available through 19 rays. Use assertions, little-endian input and add `-lcrypto` to the first command on Linux.

~~~sh
c++ -std=c++17 -O3 -DSEEDEQ tools/zero.cpp -lz -o scratch/eqread
c++ -std=c++17 -O3 tools/cosines.cpp -o scratch/cosines
python3 -B tools/eq20.py
~~~

The [fresh replay](CHECKS.md#check-full20) ran the trace reader, checked all 2,511 outputs and identified the single surviving row. The last line gives the hashes of the four inputs.
