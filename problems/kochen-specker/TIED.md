# The price of forbidding two linked pairs

Take two different orthogonal bases sharing a ray $p$. Call them $\{p,a,b\}$ and $\{p,c,d\}$. Their other four rays lie in $p^\perp$. Suppose neither $(a,c)$ nor $(b,d)$ can be marked together. These are the two **tied pairs** in [the December question](https://github.com/bwesterb/ks/blob/240a2824c8bc6fcb7d287e1b6d145ad44205e6ca/robot-research/notebook/28-three-forced-ones.md#6-what-two-impossible-pairs-cost-together). Their angles are equal, since turning both members a quarter turn in the plane gives the other pair.

**Theorem.** The minimum size is **17 rays**. Through 18 rays the common angle is at least $\arccos(1/\sqrt5)$, about $63.435^\circ$. Through 20 rays it is at least $45^\circ$. Whenever the absolute unit dot product exceeds $7/10$, a set of at most 20 rays with the tied pairs contains the same rigid 19-ray example, with the pairs in the specified positions. Thus equality at 19 is unique up to orthogonal transformations. A common angle below $45^\circ$ takes at least 21 rays.

The lower bounds do not require that each of $a,b,c,d$ can be marked separately. The examples allow every one separately. Each time, if $p$ is unmarked, the two choices are linked. Marking $a$ entails marking $d$, and marking $b$ entails marking $c$.

## 1. Exact examples

The [four coordinate lists](https://github.com/bwesterb/ks/tree/240a2824c8bc6fcb7d287e1b6d145ad44205e6ca/robot-research/experiments/two-pairs) supplied by the earlier search are integer vectors. The [separate check](tools/tie.py) uses integer arithmetic and exact fractions, checks distinctness and reconstructs all bases and perpendicular pairs. It tries both values at a free variable after propagating all one-option clauses. It also verifies individual witness markings.

| Rays | Bases | Perpendicular pairs | Squared cosine | What follows |
|---:|---:|---:|---:|---|
|[17](https://github.com/bwesterb/ks/blob/d4b6460fd23284cdc52023e3ddb0b7b0a50c7c74/robot-research/experiments/two-pairs/tie-17.txt)|8|32|$1/5$|sharp|
|[19](https://github.com/bwesterb/ks/blob/d4b6460fd23284cdc52023e3ddb0b7b0a50c7c74/robot-research/experiments/two-pairs/tie-19.txt)|9|39|$1/2$|sharp|
|[23](https://github.com/bwesterb/ks/blob/d4b6460fd23284cdc52023e3ddb0b7b0a50c7c74/robot-research/experiments/two-pairs/tie-23.txt)|13|47|$16/25$|construction|
|[24](https://github.com/bwesterb/ks/blob/d4b6460fd23284cdc52023e3ddb0b7b0a50c7c74/robot-research/experiments/two-pairs/tie-24.txt)|13|51|$2/3$|construction|

## 2. Covering the cases

For each angle condition assume a smallest counterexample. The five named rays must stay. Every other ray must belong to a basis and have degree at least three. If it lies in none it could be restored unmarked. If it has just the two partners of a single basis, any permissible choice on the smaller set extends by marking it precisely when both partners are unmarked. The two specified pairs must therefore remain forbidden after deletion, contrary to minimality.

Enumerate all [arrangements of bases](CENSUS.md) on the chosen number of rays. For each pair of bases meeting at one ray there are two matchings of the other four into diagonals. Try both.

For a partial graph try to mark **either** forbidden pair together, extending to a complete colouring of the graph. Such a colouring must be destroyed by at least one new perpendicularity between marked vertices. Split according to the first new pair in a fixed order. An edge with endpoints at distance less than four would repeat an edge, add a basis or create a four-cycle. We may also split at a non-designated vertex missing its third neighbour. A contradiction among [determinant signs](COVER.md#geometric-leaves) ends a branch.

Through 16 rays no symmetry reduction on added edges is needed. The [reader](tools/tie.cpp) reconstructs each colouring, split, and sign contradiction from the [trace](RUN.md) produced by [a separate search](src/tied.cpp). No step assumes a lower bound on the number of rays in a KS set.

At 17 and above the [second reader](tools/tierange.cpp) also checks the [private neighbour ordering](COVER.md#keeping-a-representative-of-every-symmetry-class). All five named rays are fixed by the permutations used for ordering. For the angle condition at 17 and 18, test a putative absolute unit dot product **greater** than $1/\sqrt5$. If a pair can be refuted with three or fewer forced steps then this is [geometrically impossible](NEVER.md#2-bounding-a-coordinate-by-a-short-contradiction). At 19 and 20 test a putative absolute dot product greater than $7/10$. [Five forced steps](ANGLES.md) suffice for the analogous exclusion. In each case the reader searches from both diagonal choices independently of the hints from the [producer](src/tierange.cpp).

| Rays | Arrangements | Matching choices | Instructions checked | Sign failures | Short contradictions | Remaining rows |
|---:|---:|---:|---:|---:|---:|---:|
|5–16|286|4,394|1,089,704|125,873|0|0|
|17|310|6,568|147,457|21,566|3,132|0|
|18|650|15,100|1,044,004|169,884|26,503|0|
|19|1,905|51,112|7,773,278|1,367,408|346,025|8|
|20|5,423|162,474|68,973,919|14,885,284|2,905,672|188|

At 19 the stronger angle condition could first hold only at that order, by the previous two rows. Thus it suffices to consider minimal counterexamples to it. All eight [partial graphs](RUN.md) are isomorphic to the same displayed 19-ray example, carrying the specified pairs to $(1,16),(7,10)$. The [vertex maps](cert/tie/labels19.json) are checked for both the edges and the pairs.

For any given tied pairs above that dot threshold, take a smallest subset still containing both bases and forbidding both pairs. At 20 rays all 188 partial graphs have individual [product proofs](cert/tie/p20.xz) in the sense of [the path identities](GEOMETRY.md). The [separate trace replay](CHECKS.md#check-rr20-5) produced the same 188 rows byte for byte, and [the arithmetic check](CHECKS.md#check-tie20-geometry) verifies every product against that output. The search found proofs on 28 representatives. The checker needs no isomorphism assumption because it checks the transported identities on the actual rows. Hence the minimal subset has 19 rays.

## 3. A short rigidity proof for all eight rows

Number the 19-ray example starting at zero. Fix rays 7, 16 and 18 as the three axes. After rescaling choose

```math
\begin{array}{c|rrr@{\qquad}c|rrr}
1&1&a&0 &10&-a&1&0\\
6&1&0&b &8&-b&0&1\\
15&0&1&c &17&0&-c&1
\end{array}
```

where $abc\ne0$ by distinctness. Now use three rays, each constrained in three ways.

* Ray 0 is perpendicular to 8 and 10, so it is $(1,a,b)$. Perpendicularity to 17 gives $b=ac$.
* Ray 2 is perpendicular to 6 and 10, so it is $(1,a,-1/b)$. Perpendicularity to 15 gives $ab=c$.
* Ray 9 is perpendicular to 1 and 8, so it is $(1,-1/a,b)$. Perpendicularity to 15 gives $abc=1$.

Thus $a^2=b^2=c^2=1$. Changes of axis signs make $a=b=c=1$. Ray 11 is the common perpendicular of 1 and 6. In order, the rays $12,14,4,13,3,5$ are the common perpendiculars of

```math
      (0,8),\quad(2,6),\quad(12,18),\quad(4,18),\quad(11,17),\quad(9,15).
```

This determines everything. The geometry forces both diagonal angles to be $45^\circ$, even if further orthogonalities had initially been allowed.

## 4. How to check

Follow [the census instructions](CENSUS.md#replay) to supply the inventory through 20 and check the [angle bounds](ANGLES.md). Use a little-endian computer and assertions. Add `-lcrypto` on Linux.

~~~sh
c++ -std=c++17 -O3 tools/tie.cpp -lz -o scratch/tiecheck
c++ -std=c++17 -O3 tools/tierange.cpp -lz -o scratch/readrange
python3 -B tools/tieproof.py
~~~

The [combined reader](tools/tieproof.py) compares the emitted rows byte for byte, checks their labels, and prints the hashes of all traces. The [full replay through 20](CHECKS.md#check-fulltie) checks all thresholds and the equality cases. For a positive control, `tools/tie.py --control` also feeds the 17-ray arrangement to the first search and requires surviving cases. This control uses the compiled `src/tied.cpp` as `scratch/tied`.

The tied-pair condition follows from KS uncolourability whenever two bases meet. Knowing its exact price alone does not determine the price of simultaneously forbidding **all** choices everywhere.
