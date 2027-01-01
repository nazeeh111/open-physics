# What the edge-completion proof must establish

Assume a counterexample of minimum cardinality. The vertices are distinct real lines. Use all their perpendicular pairs as edges and all their orthogonal triples as bases. A marking is independent if it contains no edge. It must meet every basis. The point of the certificate is to exclude *every possible choice of the edges outside the bases*, up to relabelling. The rules below specify the checks that allow the proof to be replayed independently of the search.

Every vertex of a smallest counterexample belongs to a basis. A vertex in none can always be added back unmarked. Every vertex has degree at least three. A vertex with just its two basis partners can be marked last exactly if neither partner was marked. The graph has no four-cycle because distinct real lines have just one common perpendicular. Thus the basis list is one of the [checked arrangements](CENSUS.md). We can skip at most ten bases by the [separate area argument](TEN.md).

## Necessary conditions on a partial graph

Every stage knows the **entire list of bases**, henceforth fixed, and some additional edges. A possible future edge must have endpoints at distance at least four, or in different components. Distance two would make a new triangle. Distance three would make a four-cycle.

Let $I(v)$ be the set of bases containing $v$, $k_v=|I(v)|$, and $B(v)$ the vertices that share a basis with it. In a partial graph set

```math
 A_v=\bigcup_{w\perp v\ {\rm already\ recorded}} I(w),\qquad p_v=|A_v| .
```

Here $A_v$ includes all bases through $v$. The sets $A_v$ can only grow. Write $T$ for the number of bases.

**Frame principle.** If three mutually perpendicular axes do not form a basis in the list, at least four bases avoid all three coordinate planes. Mark the rays in one pair of opposite closed octants, omitting the axes. This never marks an edge. Each basis meeting a coordinate plane, but different from the frame, is hit for every choice. An untouched basis is hit for three of the four choices. If all choices fail, at least four different bases must be untouched. See [the proof with boundary cases](TEN.md).

* One generic frame through $v$ gives $p_v\le T-4$.
* If $v,w$ form an extra edge, a frame through both gives $|A_v\cup A_w|\le T-4$. In the complete graph the lists overlap in precisely the $k_v+k_w$ bases through the two endpoints. Another overlap would give either a common perpendicular in the set or a four-cycle. Neither is possible. When an extra edge is inserted, the two counts increase by $k_w,k_v$, respectively. Thus a *prospective* edge requires $p_v+p_w\le T-4$, using the current counts. This condition is monotone.
* For a vertex $w\ne v$ currently not joined to $v$, suppose $|A_v\cup I(w)|>T-4$. A future edge $vw$ is impossible since it would force $I(w)\subseteq A_v$. In a frame with first axis $v$ and a second axis normal to both $v,w$, at least the bases in $A_v\cup I(w)$ meet the coordinate planes. The frame must itself be a listed basis. So $w$ must be adjacent to a member of $B(v)$. This is the source of the clauses labelled V in the trace.

The frame idea and rule V occur in the [26 December notes](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/robot-research/notebook/23-sharper-rules.md). All these conditions are used for possible completions with their entire list of perpendicular pairs present.

## Two further rejections used in the sparse runs

**Low multiplicity.** If $k_v\le2$, at least five bases avoid $N(v)$, the set of neighbours of $v$. Suppose only four did in the complete graph. For each member $w$ of one of these bases the rule V argument forces $w$ to be perpendicular to some partner of $v$. Its projection to $v^\perp$ lies along one of the two lines of that partner's basis in this plane. The three projections within any untouched basis are nonzero, no two parallel and no two perpendicular. Parallel projections would put $v$ in the span of two members, making the third perpendicular to it. Perpendicular projections cannot cancel their nonzero components along $v$. So each basis through $v$ can account for at most one of the three projections. This requires $k_v\ge3$. The condition $p_v>T-5$ for $k_v\le2$ already precludes completion in a partial graph.

**Using a listed basis as the frame.** Fix a basis $F$. Let $U$ count bases disjoint from $F$ that have no recorded contact with it, meaning no edge to any of its three vertices. For $i\in F$ let $s_i$ count distinct neighbours of $i$ outside $F$ belonging to at least one basis disjoint from $F$. Necessarily

```math
 U\ \ge\ \min\left(4,\sum_{i\in F}\max(0,2-s_i)\right). \tag{1}
```


First prove it on the full graph. For each octant choice, mark $i$, omit the other axes and take all non-axis rays in the two closed octants except neighbours of $i$. All bases meeting $F$ are hit. A disjoint basis has at most one contact with $F$. If that contact is at another axis the basis is hit automatically. If the contact is at $i$, the basis is missed on two of the four octant choices, precisely the choices containing the discarded side ray. Reusing the same side ray does not enlarge this set of two. Without any such ray at $i$, all four failures must come from untouched bases. With one, at least two must. If there is one at each of two different axes the two sets of required failures intersect in one choice, because they specify signs of two different coordinate products. Then at least three untouched bases are needed. Each untouched basis misses just one choice. These cases imply (1).

For a partial graph, each future contact increasing $s_i$ by one costs at least one previously untouched basis. A disjoint basis can have at most one contact in the final graph. If $U<4$ and $U$ is below the sum of the deficits, it stays below as contacts are added. This proves the stated partial check. The producer uses the equivalent calculation $U=T-\sum_{i\in F}p_i+2(\sum_{i\in F}k_i-2)$. Every basis meeting $F$ occurs in all three lists, and every other basis occurs at most once. The verifier counts the union directly.

## Keeping a representative of every symmetry class

Call a ray in just one basis private. Choose a lexicographically largest vector of adjacency bits, with 1 preferred, reading pairs $i<j$ in increasing order of $i$ and then $j$, under the following permutations that preserve the basis arrangement.

* Exchange any two private vertices of one basis. For such a pair $u<v$, the smallest outside neighbour of $u$ must precede that of $v$. Each exists by the degree requirement and they cannot coincide by the four-cycle condition. Otherwise swapping $u,v$ improves the first differing adjacency bit.
* In the optional `ORDER` variant, put all isolated triples at the end of the numbering in consecutive groups of three. Exchange any two of those groups. For two first vertices $u<v$ of the groups, if $v$ has a neighbour $x<u$, then $u$ needs an outside neighbour with index at most $x$. Otherwise exchange the groups. At the first earlier row distinguishing the groups any contact must use a first vertex because private minima are ordered. This would improve the bit vector.

Select a simultaneous lexicographic maximum, so these conditions hold together. These arguments need no other permutations. In the trace reader, an edge forbidden by a smaller branch remains excluded in its later siblings. For the private pair, all possible neighbours of $v$ at or below the earliest possible outside neighbour of $u$ can be removed. For the two groups only remove those strictly earlier than both $u$ and its earliest possible outside neighbour. Iterate to a fixed point, including actual neighbours in the minima. If there is no possible or actual neighbour for $u$, the minimum-degree rule suffices. These filters lose no chosen maximal representative.

## Geometric leaves

For unit representatives of the rays and a path $i-j-k-l$ on four distinct vertices,

```math
 i\cdot l=\det(i,j,k)\det(j,k,l)\ne0 .
```

This follows in coordinates with $j,k$ the first two axes. Represent each determinant sign by a bit, one for negative, using the increasing order of its two endpoints and the common neighbour in the middle. That neighbour is unique. Reversing the endpoints flips the bit. In a triangle cyclic permutations have equal signs, which the checker enforces by two equations. For any two paths with the same unordered endpoints the products of the two signs must agree. The verifier generates these equations over the field of two elements and rejects on a reduced equation $0=1$.

The [producer](src/complete.cpp) introduces a single variable for a basis and a variable per other two-edge angle, assigning columns in the order they are encountered and eliminating high columns first. The [reader](tools/cover.cpp) uses the unordered endpoint pair as a fixed column, explicitly relates the three columns in a triangle, and eliminates low columns first. Both add paths when a new edge is inserted. The edge can be first, middle or last on the path. Backtracking discards equations introduced since the parent.

## Trace format and acceptance

A trace is a gzip stream of little-endian 32-bit words in preorder. Assertions must be enabled, and a little-endian machine is assumed. The C++ reader gets the ray count, the directory of connected binary lists checked by the mass test, the inclusive lower and upper basis counts, a zero-based part and positive part count, the trace and the [inventory file](cert/basis26.sha256). It supports 3 through 26 rays and a basis count up to the ray count, sufficient by [convexity](CENSUS.md). Within each basis count, components are listed as a nondecreasing sequence of triples (ray count, basis count, record index), in lexicographic order. The part number selects the overall zero-based row number in the range modulo the part count. `ORDER=1` activates the isolated-group permutation and associated cuts. It must be unset for ordinary traces. The producer tests a compile-time definition and the reader tests presence in the environment. The printed record indices are one-based, even though the partition numbers are zero-based. The unused bits at positions 10 through 27 of hints of types 4 through 7 must be zero.

Each nonterminal record explains why any surviving completion must include at least one of a particular list of possible edges. The verifier reconstructs the list. Children are read in order of increasing endpoint index, for a marking in lexicographic pair order. Child $j$ inserts the $j$-th edge and forbids all earlier ones. These cases are disjoint and cover every completion by considering its first chosen edge. An empty list closes the node.

| Word | Check or action |
|---|---|
|0|The path-sign equations contradict one another.|
|Positive below `0x40000000`|The set bits name an independent marking meeting every listed basis once. It must be broken by a new internal edge.|
|`0x40000000 + j`|Vertex $j$ has degree below three and needs an incident edge.|
|`0x50000000 + 32i + j`|Rule V requires $j$ to meet some basis partner of $i$.|
|`0x60000000 + 32i + j`|Ordered private minima require an earlier outside neighbour at $i$.|
|`0x70000000 + 32i + j`|The isolated-group rule requires an outside neighbour at $i$ no later than the first outside neighbour of $j$.|
|`0xfffffffc`|Low multiplicity or (1) fails.|
|`0xfffffffd`|A whole input was left unresolved. The checker ends with a nonzero exit status.|
|`0xfffffffe`|Emit this exact partial graph for a separate geometric proof.|
|`0xffffffff`|The one-axis or extra-edge frame bound fails.|

A terminal output graph is a **remaining obligation**, even when the reader exits normally. Its adjacency must match the corresponding row of the geometric input, and that row must have an independently verified impossibility certificate for **distinct rays satisfying every displayed edge, with any additional perpendicular pairs allowed**. A proof that insists every nonedge stay nonperpendicular is insufficient. The reader can accept an output graph without testing uncolourability since forbidding even a colourable graph by a valid non-embeddability proof excludes every completion of it. Additional colouring tests are diagnostic.

Acceptance of a whole order requires the mass test, disjoint and exhaustive ranges and parts, no unresolved rows, complete consumption of the traces and checked impossibility of every emitted graph. Agreement of two counts, or the producer's success exit alone, cannot establish it.
