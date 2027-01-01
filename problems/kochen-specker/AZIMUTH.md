# Six bases away from a private ray’s perpendicular plane

**Theorem.** In a minimum uncolourable set of at most 30 real rays, at least six bases avoid the perpendicular plane of each ray that lies in only one basis. The calculation below exhausts the equality case of the five-basis bound.

Consider a smallest counterexample on at most 30 rays. In its graph every ray is in an orthogonal triple, which we call a basis. A ray in just one basis is **private**. Each ray has at least three neighbours, since a ray whose only neighbours are its two partners in one basis can be coloured last.

Fix a private ray $p$, whose one basis is $p,e,f$, and use $p$ as the vertical axis. The [plane theorem](EQUATOR.md) requires at least five bases disjoint from the horizontal plane. We investigate the equality case. Supposing there are five, call them the outside bases.

## 1. A circle with a single vacancy

Represent every ray outside the horizontal plane, except $p$, by an upward vector and place its horizontal projection on an oriented circle. Here we keep the **direction** of the projection, so opposite points of the circle are different. Count one occurrence for each member of each outside basis. A ray shared by two such bases counts twice.

A basis gives three directions with every consecutive angle strictly between $90^\circ$ and $180^\circ$. For any two members the horizontal dot must be negative to cancel the positive vertical product. This gives the lower bound. The other two gaps are each more than $90^\circ$, giving the upper bound. In particular two members never have the same angle modulo $90^\circ$.

Rotate a horizontal cross around $p$, avoiding all the projections and the two lines $e,f$. Each quadrant contains at most four occurrences. Otherwise the five outside bases would all meet that quadrant, and the corresponding [closed-octant colouring](TEN.md#1-how-many-extra-pairs-could-ten-bases-have) would work. Thus **the occupancies are 4, 4, 4 and 3 in some order**. Call the quadrant containing three the vacancy.

At any crossing other than the lines $e,f$, at most one outside basis can touch the cross. Otherwise, at the crossing itself only three bases could miss the coordinate planes, impossible by the same octant argument. The only exception is a cross that gives a listed basis with $p$, hence precisely $e,f$.

Turn the cross in increasing angular order. A crossing from quadrant $j$ to $j-1$ must enter the vacancy. It leaves the new vacancy at $j$, so the next crossing comes from $j+1$. This rule also orders simultaneous crossings at the exceptional cross. In fact, if $m_j$ occurrences cross out of quadrant $j$, its occupancy changes by $m_{j+1}-m_j$. The prescribed sequence of single moves with the same total has the same initial and final vacancy, since the weighted sum of the quadrant counts modulo four decreases by one per move. This fixes the four differences, and the sum fixes the four multiplicities. The actual ordering of a tie can be chosen that way.

Begin at the exceptional cross and sweep a quarter turn. Write $s$ for the number of occurrences at that cross, from zero to five. Choose the numbering of the quadrants so the first move leaves quadrant zero. The fifteen occurrences in order have direction codes

```math
    a_i=100(i\bmod 4)+\max(0,i-s+1),\qquad i=0,\ldots,14 .
```

A quarter turn has code 100. These are **order codes**, not approximate angles. They preserve orientations and all comparisons to multiples of a quarter turn, even for directions obtained by rotating another through $90^\circ$ or $180^\circ$. Every test below uses only such comparisons. An equal ray in two different outside bases is possible only when $s=5$, for the two occurrences at 0 and 4. Test both equality and distinctness there.

Enumerate partitions of the fifteen positions into triples with all three circular gaps strictly between 100 and 200. The numbers for successive $s$ are 174, 174, 112, 64, 37 and 22. No assumption is made that every partition can be realized.

## 2. Keeping the obstruction to leaving the pole unmarked

Let $A$ be the union of the five outside bases. We need only keep enough rays to enforce that $p$ cannot be unmarked. Every other basis, apart from $p,e,f$, consists of a horizontal ray $t$ and two partners with opposite projections on the diameter perpendicular to $t$. A nonvertical ray above the plane can be perpendicular to at most one horizontal ray because two horizontal rays already have $p$ as their unique common perpendicular.

Keep $p,e,f$, all of $A$, and every basis at $e$ or $f$. For a horizontal ray $t$ other than $e,f$, there are three facts.

* It cannot be perpendicular to another horizontal ray, or $p$ would have another basis.
* It has at most one perpendicular neighbour $x$ in $A$. Two such neighbours would give a simultaneous crossing away from the exceptional cross.
* Every other neighbour apart from $p$ is in a basis with $t$. Indeed a neighbour above the plane and outside $A$ is in a basis with some horizontal ray. That ray can only be $t$.

If $x$ is absent, discard $t$ and its partners. Restore $t$ marked and its partners unmarked once a colouring with $p$ unmarked has been found. If $x$ is present and shares a basis with $t$, discard its other partner. This partner will always be unmarked. For the remaining bases at $t$, keep $t$ and all their partners only if there is at least one such basis. They are pairs lying entirely outside $A$.

Here is why those choices work. If $x$ is marked, $t$ must be unmarked. Its possible basis with $x$ is met. If $x$ is unmarked, choose $t$ and clear every one of its retained partners. None of those partners has any other basis. All other rays restored in this procedure are unmarked, and the different restored marks on the plane are compatible with one another and with the selected one of $e,f$.

Consequently any original counterexample gives a retained set with no colouring omitting $p$. For each retained $t$ of this last kind, its neighbour $x$ occupies a distinct nonexceptional slot. The direction of $t$ is given by a quarter turn from $x$, and the pairs have directions equal and opposite to that of $x$.

## 3. Enumerating all the retained sets

Start with $18-d$ rays, the five outside triples and the one at $p$, where $d$ is one if the duplicate was identified and zero otherwise.

For each of the two compass diameters, pair any number of opposite occurrences of $A$ on that diameter. Pair any subset of the unused members with a fresh partner on the opposite half of the diameter. The remaining members are still adjacent to the horizontal ray normal to the diameter. Allow additional pairs of fresh partners. If a diameter has no member of $A$, it needs at least one fresh pair because the corresponding horizontal ray must have degree at least three in the original graph.

If $c$ fresh partners were added in this step, and $h$ additional horizontal rays with $r_1,\ldots,r_h$ pairs each are kept, the size is

```math
                        m=18-d+c+h+2\sum_i r_i .
```

We can insist on $m=29$ or 30. For a smaller set add fresh pairs in $e^\perp$, avoiding all finitely many angles that cause coincidence or unintended perpendicularity. Such a pair always exists. The impossibility of leaving $p$ unmarked persists under additions. This padding makes no degree assumption on the added rays.

Each $r_i\ge1$, hence $h\le4$ and each additional horizontal ray carries at most six pairs. Each compass diameter also has at most six pairs made entirely of fresh partners. Including the pairs that use aligned rays, a diameter can have seven. Order the loads in decreasing order. For equal loads use increasing slot indices. All positions not decided this way are tried. The [input checker](tools/compass.py) derives the partitions independently, checks the matching possibilities on both diameters and counts the placements of the extra horizontal rays. Its [enumeration](CHECKS.md#check-parameters) gives the following numbers.

| Aligned occurrences | Duplicate identified | Partitions | Choices of pairs and group sizes | Layouts after slot assignments |
|---:|:---:|---:|---:|---:|
|0|no|174|14|89,610|
|1|no|174|43|398,982|
|2|no|112|125|1,112,272|
|3|no|64|293|1,127,360|
|4|no|37|686|1,147,555|
|5|no|22|1,514|1,098,702|
|5|yes|22|871|884,422|
|**Total**||||**5,858,903**|

## 4. What can rule out a layout?

Build every known perpendicularity, including contacts on the plane and all listed bases. Each extra edge to be decided must join two nonhorizontal, nonvertical rays with projected angles more than $90^\circ$ apart. Angles of exactly $180^\circ$ occur only on a diameter already carrying a common horizontal neighbour. Such an edge would complete a listed basis, and was decided at the preceding step. As usual an unlisted edge cannot close a path of length two or three. The first would make an extra basis and the second a four-cycle.

The order has a further use. On a path $a,x,b$ of perpendicularities, the two endpoints span $x^\perp$. If $x$ points upward then

```math
 \operatorname{sign}\det(a,x,b)
 =\operatorname{sign}\big(p\cdot(b\times a)\big)
 =\operatorname{sign}\sin(\theta_a-\theta_b).
```

Indeed $b\times a$ is a nonzero multiple of $x$, and $p\cdot x>0$. Neither endpoint is vertical. Thus the sign follows from the order, and equality of the horizontal lines of the endpoints is impossible. At a horizontal centre or at the pole itself let this sign be a variable, changing sign on reversal.

On a simple path of three edges the sign of the endpoint dot product is the product of two such signs by the [path identity](GEOMETRY.md). All paths with the same endpoints must agree. Some dot signs are already known. An upward ray has positive dot with $p$, and two upward rays with projections at most a quarter turn apart have positive dot. For a pair involving a horizontal direction and neither ray vertical, a nonzero horizontal dot supplies the sign. The equations are linear modulo two, representing a minus sign by 1. Inconsistent signs certify geometric impossibility.

In a remaining case, give a marking that omits $p$ and respects every constraint so far. Any counterexample must introduce some further edge between marks. Branch on the first such edge, carrying the earlier forbidden choices forward. The [reader](tools/azimuth.cpp) independently reconstructs these branches, the distances and all signs used in any rejection. The [producer](src/turn.cpp) uses a different order of elimination and carries its sign equations through the search. The reader starts a fresh sign calculation on a rejection.

## 5. Verification

The trace encodes unsigned 32-bit words in little-endian order. A mask below $2^{30}$ other than zero names the proposed marking. Its children are in lexicographic order of endpoints. A zero calls for a sign contradiction. The word `0xffffffff` at a root permits a structural rejection or a sign contradiction. The word `0xfffffffe` emits a graph for independent algebra. Any unproved case or incomplete input prevents acceptance.

All **5,858,903** layouts were checked. The [independent replay](CHECKS.md#check-azimuth) consumed 57,278,060 words. Of these, 44,174,417 gave markings, 13,066,456 ended in contradictions and 37,187 emitted graphs for geometry. The [second stage](CHECKS.md#check-compass-geometry) excludes each of the 37,187 graphs by the [integer interval test](GEOMETRY.md), without a split. Its [checker](tools/cosines.cpp) uses order 30. A graph on 29 rays is padded by an isolated vertex, which can always be assigned a fresh ray. Thus no retained set works, proving the claimed improvement from five to six.

To regenerate the trace and replay it, run the following commands from this directory with assertions enabled. The checker derives the required input independently of the search. The small companion file of geometric instructions is consumed in emitted order.

~~~sh
mkdir -p scratch cert/turn
c++ -O3 -std=c++17 -DPINS src/turn.cpp -lz -o scratch/turntrace
c++ -O3 -std=c++17 tools/azimuth.cpp -lz -o scratch/azimuth
c++ -O3 -std=c++17 -DDIM=30 tools/cosines.cpp -o scratch/cosines30
python3 -B src/turninput.py 30 > cert/turn/parameters.txt
scratch/turntrace 30 0 1 10000000 cert/turn/proof.gz < cert/turn/parameters.txt > scratch/turn-graphs.txt
python3 -B tools/compass.py
~~~
