# Three independent axis lengths

**Computer-assisted theorem.** Give the three axes of the [height-four cube](HEIGHT4.md) any positive lengths. Every uncolourable subset of at most 31 rays is an orthogonal image of Conway–Kochen's 31 rays. The lengths are common to the entire set. They can be arbitrary real numbers.

For primitive triples $v,w$ use the weighted dot product $v^{\mathsf T} D w$, where $D$ is diagonal with the three **squared** lengths as entries. A common scale makes no difference. Signs and permutations of the coordinate axes preserve the list of primitive triples.

## Why there are only finitely many cases

Suppose every basis contains a coordinate axis. We can colour the set. Temporarily include all three axes and mark just the first axis. Leave the perpendicular plane unmarked. In each of the other two coordinate planes, mark one member of each perpendicular pair of non-axis directions, leaving unpaired directions unmarked. Such pairs are disjoint. Directions chosen in different planes share just one nonzero coordinate, so they are never perpendicular. All required bases are hit, even after restricting to the axes that were originally present.

We can therefore take a basis $u,v,w$ without an axis. Some member $u$ has all three entries nonzero. Otherwise, members supported on different pairs of coordinates have just one common nonzero coordinate and cannot be perpendicular. Members supported on a single pair cannot span three dimensions.

Change coordinate signs and order so $u=(i,j,k)$ with $1\le i\le j\le k\le4$. The other two members are non-axis primitive triples. If $v\times w=(x,y,z)$, then $Du$ is parallel to this cross product. Consequently the diagonal entries are proportional to

```math
(xjk,\; yik,\; zij).
```


All three must have the same strict sign. We still have to check $v^{\mathsf T}Dw=0$. Divide out the common factor, choose positive entries and sort them. This recovers **533** possible triples of squared lengths. Irrational lengths have been allowed throughout.

The [second calculation](tools/gridread.cpp) instead forms the vectors of componentwise products $u_i v_i$ and $u_i w_i$. Their cross product gives the null direction for the first two linear equations on the diagonal. The two rows are independent because no $u_i$ vanishes. The same third equation must hold.

## Accounting for the 533 triples

Rebuild the graph and prune it by the degree and basis tests of the [cube proof](HEIGHT4.md). Empty cores settle 485 cases. For 37 others a [single verified independent set per case](cert/rect4/short.txt) meets every basis in the core. The remaining **eleven** appear below. A length ratio such as $1:1:4$ refers to squared lengths, so the actual lengths there are proportional to $1,1,2$.

| Squared lengths | Core rays | Check |
|---|---:|---|
| $1:1:1$ |205| Cube |
| $1:1:4$ |85| Embedding in the cube |
| $1:4:4$ |81| Embedding in the cube |
| $4:9:9$ |49| Embedding in the cube |
| $1:4:8$ |65| 53 tree nodes |
| $1:2:4$ |79| 162 tree nodes |
| $1:2:3$ |123| 396 tree nodes |
| $1:1:5$ |61| 2,686 tree nodes |
| $4:4:5$ |61| 2,686 tree nodes |
| $1:1:2$ |177| 58,640 RUP inferences |
| $1:2:2$ |169| 30,301 RUP inferences |

**Embeddings.** Find three perpendicular integer vectors of the same positive weighted length. For a vector of the core, take its three weighted dot products with this frame and divide by the common factor. If every resulting primitive vector has height at most four, the core is isometric as a set of directions to a subset of the cube. The common length ensures that this map preserves angles. For example, at $4:9:9$ one can use $(3,0,0),(0,2,0),(0,0,2)$.

**Equality cases.** The converse construction sends the three standard coordinate vectors to such a frame. Try signed orders of the frame and keep only images of all 31 [reference rays](cert/upper.json) lying in the core. Every resulting set is a genuine copy. We need no completeness assumption about this search for copies. Any unrecognised solution would still be present in the subsequent exclusion.

**Branching trees.** The last five entries of the [short certificate](cert/rect4/short.txt) give independent sets followed by a tree in preorder. Begin with no required rays. Each nonnegative entry indexes a marking. For every basis it misses, add that whole basis to the required rays. Branch in lexicographic order of the triples, skipping choices that take the count over 31. Every child must strictly enlarge the set. A node with no affordable child proves impossibility. The special entry $-1$ is accepted only when the required set already equals a verified copy. Every possible uncolourable subset follows at least one branch, by restriction of the marking at each step.

**The two longer proofs.** Use the [same membership, degree, prefix-count and missed-basis tests](HEIGHT4.md) with one variable per ray and basis, followed by the counter variables. The edge variables can be dropped. For each proof the eight signed coordinate actions preserving the metric expand its verified independent sets. Rows of missed bases are kept in order of first occurrence. Exclude the six recognised 31-ray copies in each grid.

| Squared lengths | Independent sets | Distinct lists | Variables | Clauses | Proof |
|---|---:|---:|---:|---:|---|
| $1:1:2$ | [697](cert/rect4/1-1-2-eq.hex) | 5,112 | 5,297 | 20,490 | [RUP](cert/rect4/1-1-2-eq.rup.xz) |
| $1:2:2$ | [862](cert/rect4/1-2-2-eq.hex) | 6,477 | 5,037 | 21,179 | [RUP](cert/rect4/1-2-2-eq.rup.xz) |

The [Python checker](tools/rectangular.py) and [C++ checker](tools/gridread.cpp) each test the geometric cases, trees and inferences. The commands below include the cube prerequisite.

~~~sh
python3 -B reproduce.py height4 rectangular
~~~
