# A permanently marked ray needs at least 23 rays

**Computer-assisted theorem.** In any set of at most 22 distinct real rays in dimension three, every specified ray can be left unmarked in some Kochen–Specker colouring. There is a 25-ray set with a specified ray that must be marked. The minimum for this property lies between **23 and 25**.

Contrast this question with [forbidding a mark](NEVER.md), where the answer is exactly 20. Both conditions hold vacuously in a set with no colourings. The proofs of the small-size exclusions do not assume a colouring exists.

## Why another search is needed

Let $P$ denote a ray that has to be marked. Choose a counterexample of minimum size over all such sets and choices of $P$. Forbidding a mark at $P$ is a constraint on the colouring. For this search, every pair at $P$ outside its bases can be dropped, because the requested value there is zero.

Every ray occurs in a basis. For any other ray with no basis, delete it and restore it unmarked. If $P$ itself has no basis, colour the smaller set and restore $P$ unmarked. The smaller set has a colouring by minimality, treating the empty set separately. Every vertex other than $P$ has degree at least three in the reduced graph. Indeed a vertex with just two partners can be restored marked exactly when both partners were unmarked.

Every basis partner $q$ of $P$ is permanently unmarked. This remains true with the extra edges at $P$ removed, since marking $q$ already prevents marking $P$. By the [20-ray classification](TWENTY.md) there cannot be such a $P$ through size 20. By the [seven-base theorem](SEVEN.md), at least eight bases avoid $q$, so at least nine bases are needed altogether.

## A count for each forbidden mark

Keep $q$ and the union of the bases avoiding it. A colouring of this smaller set that marks $q$ extends to the original by leaving every removed ray unmarked. Every omitted basis already contains $q$. If $b$ bases avoid $q$ and the union together with $q$ has $m$ rays, it follows that

```math
              b\ge8,\qquad m\ge20,\qquad m=20\ \Longrightarrow\ b=11 .
```

The last implication uses the equality classification. In particular extra perpendicularities among the surviving rays cannot avoid this test, since the starting list records all bases.

At 22 rays we apply the count again after a trial deletion. Consider a vertex $j\ne P,q$ lying in a single basis. Require $j$ to be currently nonadjacent to $q$. Remove $j$ and compute the count using just the bases avoiding both $j$ and $q$. If any inequality fails, the smaller set admits a colouring marking $q$.

For the original set still to forbid marking $q$, one of two things must happen.

* A new perpendicular pair $jq$ is supplied.
* An extra neighbour of $j$ can itself be marked when $q$ is marked.

Otherwise, restore $j$ by complementing its two basis partners. All extra neighbours are already unmarked. Thus a branch must use an extra edge from $j$ to a vertex of $V\setminus N(q)$, excluding its two basis partners. Here $N(q)$ is the **current open** neighbourhood. In particular $q$ itself is in its complement. This test is used only when no such edge is known. Later additions can shrink the list, which is harmless.

## What the two readers check

The [search](src/always.cpp) and [trace reader](tools/always.cpp) use the same [independently counted basis inventory](CENSUS.md). They treat the isolated triples last. For the position of $P$ take one representative of each set of private partners in a basis, and just the first vertex of the first isolated triple for all isolated triples. All other shared rays are tried individually.

The [ordinary case-split proof](COVER.md) applies with the following changes.

* The degree requirement omits $P$. Every proposed marking omits $P$, and no extra edge incident to it is proposed. There is no plane or frame cutoff.
* Permutations must fix $P$. Private partners in a basis can be exchanged. Isolated triples not containing $P$ can be exchanged. At 22, two bases through the same shared ray can also exchange their two private members as groups when none of those four members is $P$. For the first two indices $i<j$ of those groups, a contact from $j$ to a vertex earlier than $i$ requires a contact from $i$ at least as early. Otherwise the first row distinguishing the groups would favour the group exchange. Within a group its first private member has the earlier extra neighbour, and the shared ray stays fixed.
* The word `0xfffffffc` asks for a failed count at a partner of $P$. At 21 only the first two inequalities are used. At 22 the additional word `0x90000000 + 32q + j` uses the trial deletion. The reader recomputes the surviving union directly.
* A word `0x80000000 + q` applies the [short-contradiction projection test](NEVER.md#2-bounding-a-coordinate-by-a-short-contradiction) with $q$ in place of the pole. This gives necessary inequalities on squared cosines for a real representation. No further angle assumption is made.

| Rays | Bases | Basis arrangements | Positions of $P$ tested | Trace words | Graphs for geometry |
|---:|---:|---:|---:|---:|---:|
|21|9–20|19,612|378,851|10,063,332|0|
|22|9|45|504|44,313,658|0|
|22|10|782|11,646|28,977,042|0|
|22|11|6,374|113,242|8,394,722|0|
|22|12–21|68,988|1,447,078|4,500,912|18|
|**Total**||**95,801**|**1,951,321**|**96,249,666**|**18**|

All 18 graphs occur at 22 rays with 14 bases. [Integer products of path identities](GEOMETRY.md) exclude all of them even when additional perpendicularities are allowed. The [checker](tools/one.py) uses the adjacency rows emitted by the trace reader itself.

## The upper example

Order the 49 primitive directions in the [height-two box](OUTSIDE.md) lexicographically, taking the sign of the first nonzero coordinate to be positive. Keep the zero-based indices of the set bits in the integer 62057566817821. This gives 25 directions, with 54 orthogonal pairs and 14 bases. All eight colourings mark $(0,0,1)$. This upper example was recovered by checking [subsets of the box](OUTSIDE.md#3-what-a-small-subset-of-the-box-can-force).

## Replay

Use the [census](CENSUS.md#replay) through at least 22, and the proofs for [20 rays](TWENTY.md) and [seven bases](SEVEN.md). Append `-lcrypto` to both compile lines on Linux. The [short check](CHECKS.md#check-one-geometry) covers the products and the upper example in isolation. The last command below also checks the exhaustive coverage.

~~~sh
c++ -O3 -std=c++17 tools/always.cpp -lz -o scratch/alwaysread
c++ -O3 -std=c++17 -DPRICE tools/always.cpp -lz -o scratch/readprice
python3 -B tools/one.py
~~~

The [full replay](CHECKS.md#check-all22recheck) verified 1,951,321 roots and 96,249,666 words. All 18 geometric outputs have product exclusions.
