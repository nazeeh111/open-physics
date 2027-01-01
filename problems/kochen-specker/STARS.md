# At most one threefold ray on 26 rays with twelve bases

**Computer-assisted theorem.** In an uncolourable family of 26 distinct real rays with exactly twelve geometric bases, at most one ray belongs to three bases, and none belongs to four. Only two multiplicity profiles remain.

| Rays in one basis | Rays in two bases | Rays in three bases |
|---:|---:|---:|
|16|10|0|
|17|8|1|

There are 36 occurrences spread over 26 rays, and every ray must occur by the [lower bound through 25](LOWER.md). This gives the table once the theorem is proved. The [nine-basis bound](NINE.md) already excludes multiplicity four. The new calculation deals with two or more triple rays. It is independent of the broader [reported two-ray bound through order 30](https://github.com/bwesterb/ks/blob/3ff7d75c86d19e4c1286535ecb9b76e94bfea406/robot-research/math-model/large-stars/057zk-two-large-stars.md).

## What a projection can rule out

Use all perpendicularities, and fix any present ray $p$ as the vertical axis. Call the rays perpendicular to $p$ horizontal. Call the rest, apart from $p$, active. An untouched basis consists entirely of active rays. Write $t$ for their number and $d(w)$ for the number containing $w$. By the [plane theorem](EQUATOR.md), $t\ge5$.

We use the following consequence of [switching projection groups](https://github.com/bwesterb/ks/blob/3ff7d75c86d19e4c1286535ecb9b76e94bfea406/robot-research/math-model/connectivity/051l-quadrant-switches.md).

* At $t=5$ there are at most two repeated directions among the untouched bases, and none occurs three times.
* At $t=6$ there is at most one direction in three untouched bases.
* In either case a direction $w$ in $t-3$ untouched bases must be perpendicular to a horizontal $y$ with a horizontal partner $z$, so $(p,y,z)$ is a basis. Every untouched basis contains a neighbour of $y$ or $z$. Exactly $t-2$ of them use the side of $y$, and two use that of $z$. Different such $w$ require different pairs.

Here is the proof. Represent each active direction by $(b,1)$ with $b$ in the horizontal plane. Perpendicular active rays have planar dot product $-1$, so their smaller angular separation exceeds a quarter turn. A horizontal has at most one perpendicular horizontal partner. Each active ray has at most one horizontal neighbour, by uniqueness of the common perpendicular with $p$.

For each perpendicular pair of horizontals, group all their active neighbours together. Give the neighbours of each unpaired horizontal a group, and put every remaining active ray in its own group. Within a group all planar angles agree modulo a quarter turn. No untouched basis uses a group twice. Perpendicular projections cannot have planar dot product $-1$, and parallel projections of two perpendicular rays would make their third direction horizontal.

For counting, rotate the groups independently by sufficiently small angles to give distinct residues modulo a quarter turn. This preserves the strict separation and all relations within each group. Divide the circle into four open quadrants avoiding every direction on their boundaries. The active rays in any one quadrant are independent. With $p$ unmarked they can be extended to hit every basis except possibly the untouched ones. Neighbours of the same horizontal all lie in two opposite quadrants, and its partner uses the other two. Mark a horizontal exactly when the chosen quadrant has the opposite parity to its active neighbours, assigning empty sides consistently. This works because a basis with one horizontal and two active rays has opposite active projections.

So each quadrant must miss some untouched basis. Write $m_j$ for the number missed by quadrant $j$. Each untouched basis uses three quadrants, so $\sum m_j=t$ and each $m_j\ge1$.

Sweep the quadrant boundaries across a single group. Let $w_j$ count its untouched occurrences in quadrant $j$ just before they move to $j-1$ modulo four. Afterwards the number missed is $m_j+w_j-w_{j+1}$. In particular

```math
\max_j w_j-\min_j w_j
\ \le\ \sum_j \max(0,w_{j+1}-w_j)
\ \le\ \sum_j(m_j-1)=t-4.
```


If $d(w)\ge t-3$, one quadrant has at least $t-3$ occurrences, and the others have at least one each. The group uses at most $t$ occurrences, so the counts must be $(t-3,1,1,1)$ up to cyclic order. The group needs a pair of horizontals and exhausts every untouched basis. Opposite quadrants give the two side counts. No other such direction can belong to this group.

At $t=6$ a second such group would meet all three untouched bases through the first direction. Each of its two horizontals has at most one common perpendicular with that direction. This accounts for at most two bases.

At $t=5$ three such groups would determine every untouched basis. Their original residues modulo a quarter turn are distinct because their horizontal pairs are different. Fix the quadrant a basis misses. Along the other three consecutive quadrants the residues must increase strictly by the angular separation, so the three planar unit directions $e_i$ are determined. Writing the planar vectors as $\rho_i e_i$, the three equations $\rho_i\rho_j=-1/(e_i\cdot e_j)$ determine all positive lengths uniquely. This permits at most four bases, a contradiction.

## Applying the rule before the graph is finished

The entire basis list is fixed. An extra pair can never create a new basis. As more pairs are specified, the untouched list at $p$ can only shrink. At five untouched bases the list is final. At six it is also final if some $w$ already occurs three times in that list.

Indeed, a further contact would have to remove exactly one of the six. It must remove a basis through $w$, leaving it in two of the final five. The new neighbour cannot be $w$, which would cost three bases. It is therefore a common perpendicular of $w$ and $p$. The five-basis result says it belongs to a basis with $p$. But all such contacts were fixed at the start. This contradiction justifies the test even at a partial graph.

In these final lists a repeated direction at the threshold forces the paired group described above. If the first horizontal neighbour is missing, it must be supplied. Once it is known, the two side capacities are fixed. Each untouched basis still missing both sides must acquire a contact to one of them. If only one side has available contacts, branch over those contacts. An empty choice is a rejection.

## Prescribing a threefold ray

Now take a ray $p$ in three bases. Trying to mark $p$ leaves exactly nine other bases, each essential by the [eight-context result](NINE.md). This gives a second disjunction, related to [directed contacts](https://github.com/bwesterb/ks/blob/3ff7d75c86d19e4c1286535ecb9b76e94bfea406/robot-research/math-model/base-types/056ac-directed-contacts.md).

Suppose $i$ is currently active and all its currently active shared basis partners lie in a single basis through $i$. If there are none, take any basis through $i$. In the completed graph either $i$ becomes perpendicular to $p$, or $i$ needs an extra neighbour that is still active.

Otherwise omit the indicated basis. Mark $p$ and meet the other eight. If the omitted basis was missed, mark $i$ and clear all its marked neighbours. Every cleared neighbour was a private partner of $i$ in another basis, which is now met by $i$. This gives a colouring, a contradiction. A currently inactive partner cannot later become active, so it is safe to use this test before completion.

## Coverage and replay

The [directory calculation](ISOLATED.md) starts with all 7,962 arrangements. It verifies 6,480 directly and defers 1,482. Its separate continuations settle the 78 deferred arrangements with at least three isolated bases. The other 1,404 split as follows.

| Condition on multiplicities | Deferred arrangements | Check here |
|---|---:|---|
|Some ray occurs at least four times|9|[Nine-basis bound](NINE.md)|
|Exactly three triple rays|3|185 proof words|
|Exactly two triple rays|248|11,398,737 proof words|
|Exactly one triple ray|818|Outside this calculation|
|Every ray occurs at most twice|326|Outside this calculation|

The [driver](tools/stars.py) checks every index and classifies the actual triples. The [producer](src/star12.cpp) and [independent reader](tools/starread.cpp) use the [ordinary completion rules](COVER.md), [reservations](BUDGET26.md) and [private-ray bound](AZIMUTH.md). The producer uses running counts and bit masks for repeated incidences. The reader reconstructs sets of touched bases and counts the incidences of each direction in their complement.

In the [251 continuations](cert/stars.json), the reader checks 11,398,922 words. There are 1,659,149 determinant-sign rejections, 396,981 projection rejections, 366,260 disjunctions forcing a side and 1,861,622 disjunctions from prescribing a triple ray. The other words are ordinary disjunctions. The reader rejects all deferrals and all requests for further geometric analysis. It also rejects six deliberately damaged streams.

After the prerequisites for [the isolated calculation](RUN.md) and the [arcs data](NINE.md), run

~~~sh
python3 -B reproduce.py nine isolated stars
~~~

The result covers every arrangement with at least two triple rays. The two rows outside this calculation still need separate arguments for a complete twelve-basis exclusion.
