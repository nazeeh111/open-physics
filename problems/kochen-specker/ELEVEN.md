# Which eleven bases could still work?

**Theorem.** Suppose a smallest real Kochen–Specker set has at most 30 rays and exactly eleven bases. Then at least one basis shares no ray with any other basis. If the set has 26 or 27 rays then at least **two** bases are isolated in this sense, and **no ray belongs to three bases**.

The theorem counts all bases, including any triples whose constraints happen to be redundant. An isolated basis can still have perpendicular pairs to the rest of the set. The result does not exclude eleven bases.

The [nine-base result](NINE.md) separately excludes rays in three bases at all five orders. We keep the breakdown below independent of that longer calculation. The [lower bound](LOWER.md) allows us to start at 26. The arrangement is the list of triples up to renaming rays, before deciding which additional perpendicularities occur. The first column of counts already uses the fact that every ray is in at most three bases. Subsequent counts use the argument below.

| Rays | Arrangements | Excluded here | Still possible | Minimum isolated bases among survivors |
|---:|---:|---:|---:|---:|
|26|223|202|21|2|
|27|90|69|21|2|
|28|35|15|20|1|
|29|15|2|13|3|
|30|6|0|6|5|

A useful feature of eleven bases is that the entire arrangement can be specified on **at most seven** vertices. We show how to generate it and how angular probabilities constrain the missing edges. The numerical certificates for ruling out 288 arrangements consist of just [five rows of integers](cert/prices.json).

## 1. The graph of shared rays

Every ray belongs to a basis by minimality. By the [seven-basis theorem](SEVEN.md), every ray is in at most three bases. Write $k_v$ for its number of bases, and call it shared when $k_v\ge2$. The sum of $k_v-1$ over the shared rays is $33-n$, where $n$ is the total number of rays.

Keep just the shared rays as vertices. Label each by 2 or 3. Connect two when they belong to a common basis. The graph has no four-cycle since two rays have just one common perpendicular. Every triangle must be a basis. Every edge in no triangle must be completed by a private ray. For each shared vertex, make enough further bases containing that vertex alone among the shared ones to reach its label. Fill the remaining places with isolated bases. Reject negative counts.

This recovers every arrangement and introduces no choice of where to put a private ray. Indeed, a private ray occurs in only one basis. The graph can include unrealistic arrangements, which is harmless. In particular, it need not record all perpendicularities among the shared rays.

## 2. The available neighbours

At a vertex $v$ let $a$ be its number of shared partners in bases through it, and put

```math
 s=\sum_{\text{basis partners }u}(k_u-1).
```

Use $r_j$ to count neighbours by **extra** perpendicular pairs that lie in $j$ bases, meaning the neighbour has multiplicity $j$. Set

```math
 e=r_1+r_2+r_3,\qquad b=s+r_1+2r_2+3r_3.
```

Exactly $k_v+b$ bases touch $v^\perp$. In counting the bases through the neighbours we count twice precisely those containing $v$. This uses the full list of bases.

The [plane theorem](EQUATOR.md) and its [private-ray improvement](AZIMUTH.md) imply

```math
 b\le4\quad(k_v=1,2),\qquad b\le3\quad(k_v=3).
```

By the [frame principle](COVER.md#necessary-conditions-on-a-partial-graph), for an extra pair $uv$ we have $b_u+b_v\le7$. Thus two ends with $b=4$ cannot be joined by an extra pair.

A private ray needs $e\ge1$, as does a shared ray with at most one shared partner, by the [required-neighbour argument](CUBES.md#necessary-clauses). When $k_v=3$, also $a+e\ge2$. To see this, mark $v$ and remove $v$ and its private partners, which will be left unmarked. There are just eight bases left. If no neighbour remains, prescribe a mark at any member of one of these bases. If only one remaining neighbour of $v$ has to be avoided, it belongs to one of the eight bases. Pick one of its two partners in that basis and prescribe a mark there. At most seven bases avoid the prescribed mark, so [the prescribed-mark theorem](SEVEN.md) applies. Either way we could finish the original colouring.

## 3. What one ray can contribute

Use the [shared-ray probability bound](FAN.md), including its notation $F,A,D_v$. The event counted at $v$ requires it to beat both partners in at least one of its bases, but lose to a competitor. Its competitors are the $e$ extra neighbours and, only when $v$ is shared, the $a$ shared partners. We need

```math
                         \sum_v D_v\ge1 .
```

The following costs are upper bounds in millionths. In each row the columns are indexed by $e$, starting with **zero**. A dash indicates a count above the budget, and some entries need not be used.

| $k_v$ | $a$ | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|---:|
|1|any|0|15,553|31,105|33,729|36,353|
|2|0|0|23,494|46,988|55,552|62,210|
|2|1|15,553|38,203|54,599|62,210|–|
|2|2|31,105|53,473|62,210|–|–|
|2|3|46,658|62,210|–|–|–|
|2|4|62,210|–|–|–|–|
|3|0|0|28,080|56,160|70,482|–|
|3|1|23,494|51,574|70,482|–|–|
|3|2|46,988|70,482|–|–|–|
|3|3|70,482|–|–|–|–|

In the row $k_v=a=2$, with one extra neighbour, replace 53,473 by **46,658** when both shared partners are in the same basis through $v$.

Here are the derivations. Measure gaps in quarter turns as in the [circle calculation](FAN.md#2-a-circle-calculation). Write

```math
 U=2F(1/2)-F(1),\qquad C=A(3).
```


* For a private ray, the two partners divide the circle into two gaps of length one. Split these with the extra neighbours. By concavity the greatest sum of the gap contributions occurs when each side has equal subintervals and their counts differ by at most one. The latter follows by concavity of $xF(1/x)$. Subtract $2F(1)$. This gives the first row.
* For two bases, a single partner can contribute at most $U$, since it can only defeat a leader of the other basis. A single extra neighbour contributes at most $C$, by the [folded circle argument](FAN.md#5-exact-verification-and-scope). For three competitors use the seven-line bound in that proof. For four use $2A(4)$.
* For three bases, a single shared partner contributes at most $C$, since only two other bases can be led. For one extra neighbour, fold the azimuth modulo $\pi/2$. For $0\le r\le\pi/4$ the competitor interval projects injectively up to endpoints. Its intersection with the three complementary sets has length at most $\min(2r,3(\pi/2-2r))$. Dividing by $\pi$ and integrating as in (4) of the circle argument gives $(3/2)A(8/3)$. Add these bounds for up to two competitors. Use $3A(3)$ for three.

### When a competitor is a basis partner

Four entries for two bases use the positions of the partners. Denote the two pairs of lines by $A,B$, and their union by $Q$. For a competitor set $S$ the angular probability is

```math
 L(A\cup S)+L(B\cup S)-L(Q\cup S)+L(Q)-4F(1),
```

where $L$ sums $F$ over successive gaps. This is [equation (5)](FAN.md#4-seven-lines-and-the-exceptional-case).

Adding a point inside a gap of length $g$ changes its contribution by

```math
              F(x)+F(g-x)-F(g),\qquad 0<x<g .
```

For $g\le1$ the change is at most $U$, since $2F(g/2)-F(g)$ increases with $g$.

First take one or two shared partners and just one extra neighbour. If both partners are in one pair, say $A$, the change in the $B$ term cancels the change in the subtracted term, so the total is at most $3U$. Otherwise let $a=1$ or $2$, with at most one partner in each pair. Before adding the extra neighbour the cost is

```math
       a\big(F(g)+F(1-g)-F(1)\big)
```

for either gap length $g$ of $Q$. Each shared partner can contribute only when the opposite basis is led, and these events are disjoint.

If the extra neighbour falls in a gap bordering one of the shared partners, its change in one of the positive terms cancels the change in the subtracted term. The cost is at most $(a+1)U$. In any other gap, name its length $g$. The two positive terms split gaps of length one. Each shorter end cancels against part of the negative change, leaving a gain of

```math
 F(1-x)+F(1-g+x)+F(g)-2F(1)
 \le 2F(1-g/2)+F(g)-2F(1).
```

After adding the starting cost the result is concave in $g$. Bound it by the tangent at $58435/100000$ for $a=1$, and at $55603/100000$ for $a=2$. The endpoint values give the stated 38,203 and 53,473 bounds.

Finally take one shared partner and two extra neighbours. Put the shared partner at 0, so $A=\{0,1\}$, $B=\{g,1+g\}$. If an extra neighbour is in a gap incident with 0, perturb the competitor at 0 into that gap and take the limit. If both extra neighbours are in the same gap any perturbation suffices. In both cases there are at most two occupied gaps. The [two-gap bounds](FAN.md#4-seven-lines-and-the-exceptional-case) give at most 53,904 millionths. The remaining case has one neighbour at $g+x$ between $g$ and 1, the other at $1+y$ between 1 and $1+g$. Cancelling equal terms in the display for $L$ gives

```math
 2F(g)+2F(1-g)+F(g+x)+F(1-g-x+y)+F(1-y)-4F(1).
```

The first four arguments sum to two, as do the final three positive arguments. Concavity bounds the expression by $4F(1/2)+3F(2/3)-4F(1)$, less than 54,599 millionths.

## 4. Checking five short inequalities

For each choice of $r_1,r_2,r_3$ scale the tabulated cost by 1,000 to get billionths. Make the following adjustments using a row of the certificate.

1. Its first three entries concern pairs of multiplicities $12,13,23$ in that order. For each incident extra edge between different multiplicities, subtract the corresponding entry at the lower-multiplicity end and add it at the higher end. The two adjustments cancel.
2. Regard the last nine entries as a three-by-three matrix $M$, row by row. They are all nonnegative. For an end with multiplicity $i$ and opposite multiplicity $j$, subtract $M_{ij}$ if $b=4$, and otherwise add $M_{ji}$. The sum over the edge is nonnegative because at most one end has $b=4$.

For an actual completion the new sum can only increase. At each vertex independently take the **maximum adjusted cost** over all allowed neighbour counts. This is a further upper bound. If even one of the five rows gives a sum below a billion, the arrangement is impossible. This is a linear programming certificate whose verification needs only integer additions and comparisons. The search for useful coefficients plays no role in its validity.

## 5. Two checks

[The first verifier](tools/eleven.py) adds shared vertices one at a time, keeping one graph for each isomorphism class preserving multiplicity. On restricting a graph to fewer vertices no required number of basis slots can increase. A triangle becomes an edge, a singleton or nothing. Thus the slot tests during construction are safe. The program [recovers the counts above](CHECKS.md#check-eleven) and recomputes the costs with directed rounding.

[The second verifier](tools/elevencheck.py) uses the displayed table, rational inverse-cosine intervals and all labelled graphs with the multiplicities in a fixed order. It does not merge isomorphic graphs. The [results](CHECKS.md#check-elevencheck) count 76,465 labelled arrangements at order 26 and 5,462 at order 27. They give the same restrictions on triple rays and isolated bases.

~~~sh
python3 -B tools/fan.py
python3 -B tools/eleven.py
python3 -B tools/elevencheck.py
~~~
