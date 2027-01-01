# Ten scalar choices suffice

**Theorem.** Suppose a real three-dimensional Kochen–Specker set with at most 30 rays is minimal under deletion. Pick a basis containing a ray shared with another basis. Use this basis as the coordinate axes. All the rays can be recovered as rational functions over the rationals of at most **ten** numbers. These satisfy a nonzero polynomial equation. Consequently the coordinate ratios after fixing **any** basis have transcendence degree at most **nine**.

Such a starting basis exists. There are at least eleven bases by the [ten-base theorem](TEN.md), hence at least 33 positions among at most 30 rays. Changing from one basis to another needs only normalisation and matrix operations, an algebraic extension that cannot increase the number of algebraically independent coordinates. We count parameters, with no claim that the remaining polynomial systems are easy to solve.

This improves the [eleven-parameter argument](FREEDOM.md) at fourteen or more bases. That argument already gives ten parameters at thirteen bases, nine at twelve, and eight at eleven. The new point is that a small step can require many *other* vertices still to be unknown.

## 1. Counting the unknown vertices

Use all perpendicular pairs and all geometric bases. After fixing the starting basis, keep adding every ray determined as the common perpendicular of two known ones. When this stops the known set $S$ is closed. A remaining ray has either one neighbour in $S$, in which case it is on the boundary, or none, in which case call it interior for this step.

Recall the rule from [the reconstruction argument](FREEDOM.md#2-how-to-spend-the-variables). A choice together with all rays recovered before the next choice forms a block.

1. If some boundary choice recovers a block of at least three, take it. It costs one parameter.
2. Otherwise choose an interior ray giving a largest block. In a tie prefer completing a triangle. This costs two parameters.

Every block has at least three vertices. At a two-parameter step the boundary induces a matching with isolated vertices, and no boundary edge has a common unknown neighbour. Either violation would give a one-parameter block of at least three. A two-parameter block of size three completes a triangle.

Write $s,e,t$ for the numbers of vertices, edges and bases in $S$. Let $g,i$ count boundary and interior vertices, so $n=s+g+i$. Write $b$ for the number of bases meeting $S$ in exactly one vertex. Their two unknown vertices are distinct boundary points, and these pairs are disjoint. Write $T$ for the total number of bases. Two degree counts give

```math
                 2e+g\ge3s+1,\qquad 2e+g\ge 2s+3t+b.               \tag{1}
```

Every vertex has degree at least three, and the shared vertex of the initial frame has at least four. A vertex in $k$ bases has degree at least $k+2$, since it has $2k$ distinct basis partners and degree at least three. The sum of the multiplicities on $S$ is $3t+b$ by closure.

### What a short two-parameter step requires

Suppose the largest interior start adds at most four vertices. Let $a$ be the number of bases with exactly one boundary and two interior vertices. A basis entirely outside $S$ cannot contain two boundary vertices. Its third vertex would be a common unknown neighbour of a boundary edge. Every boundary vertex outside the $b$ pairs needs a basis of its own, so $a\ge g-2b$.

Let $a_0$ count those of the $a$ bases whose boundary member lies **outside** the $b$ pairs, so $a_0\ge g-2b$. Each of these $a_0$ bases uses two interior vertices that can start its recovery. Either start recovers the boundary member and the other interior member. Each of the $b$ pairs also needs two interior neighbours, one at each end. The degree bound supplies them, since each end already has its only known neighbour and its only boundary neighbour. They are distinct by uniqueness of the common perpendicular. Starting at either recovers the entire pair.

**These sets of possible starts are disjoint.** A start shared by two bases among the $a_0$ would give their union of five rays. A start serving two pairs recovers four distinct boundary rays as well as itself. A start serving a pair and a base among the $a_0$ also gives at least five, since the boundary member of that base lies outside the pair. Hence

```math
                        2(a_0+b)\le i,\qquad 2(g-b)\le i.          \tag{2}
```

When the largest start has size three, a paired endpoint in any first-kind base is impossible, since even four vertices are too many. **Only in that case** we will use $a=a_0$. Let $f(j)$ be the edge ceiling for $j$ vertices without a four-cycle in [the earlier table](FREEDOM.md#3-how-many-edges-a-step-can-add). Each base entirely in the interior uses three such edges, and each first-kind base uses one. Thus for a two-parameter step of size three,

```math
            3(T-t)\le f(i)+2a+3b
                     \le f(i)+2\lfloor i/2\rfloor+b.              \tag{3}
```


## 2. The first and last steps

The first step costs two, since the boundary at the frame consists of rays on its coordinate planes. The only edges between them join two rays in one plane. They form a matching with their common normal already known.

The last step cannot cost two and have size at most five. For size $d$, write $E$ for the edges in the block and $G$ for those to earlier vertices. We need $2E+G\ge3d$ by the degree bound. For sizes three and four the earlier ceilings $E+G\le4,6$ and $G\ge1$ preclude this. For five the ceiling is nine, forcing $E\ge6$. A square-free graph on five vertices with six edges has one vertex of degree four and the others of degree two. Indeed the maximum-degree calculation gives at most five edges with maximum degree three. Thus all four of the latter vertices need earlier neighbours, giving $E+G\ge10$.

Four consecutive two-parameter threes cannot start the construction. Immediately before the fourth we would have $s=12,e\le15,t=4$. By (1) we have $g\ge7$ and $g-b\ge6$. By (2) this needs at least twelve interior vertices, while $12+7+12>30$.

### Losing an edge between steps

If a two-parameter three is followed by a one-parameter three, the latter adds at most five edges. To add six, it would have to be a triangle all of whose vertices are then on the boundary. Call this triangle $D$ and the preceding block $C$.

Before $C$, at most one member of $D$ was on the boundary. Thus at least two vertices of $D$ have neighbours in $C$. Those neighbours are distinct by uniqueness of common perpendiculars and nonadjacent by the four-cycle prohibition. So $C$ cannot be a triangle.

The only other possibility for $C$ is a path $u,v,w$, with $u,v$ initially on the boundary, completing a triangle with an earlier vertex. Indeed $C$ is connected, completes a triangle and adds at most four edges. The two contacts therefore use $u,w$. The third member of $D$ must already have been on the boundary since three distinct independent neighbours in $C$ are impossible. Instead of the chosen interior start, start at the member of $D$ adjacent to $u$. It recovers $u,v$ and that third member, giving at least four vertices. This contradicts the choice of a largest block.

## 3. The eleven possible lists of sizes

Assume the cost is at least eleven. There are at least six blocks, each of size at least three, so none exceeds twelve. For a block of size $d$ and cost $p$ take the edge ceilings $M_d$ from the earlier table. Its new bases comprise $A$ wholly internal bases and $B$ meeting earlier vertices. We have

```math
      3A+B\le f(d),\qquad 2B\le d-[p=2],\qquad 3(A+B)\le M_d .
```

The square bracket is one when the condition holds, zero otherwise. The second inequality uses disjointness of the boundary pairs and the interior start at cost two. Start the sums with three edges and one basis.

Partition $n-3$ by size and cost. The [short calculation](tools/starts.py) takes the maximum of $A+B$ under these three inequalities for each block. For each possible total $T\ge14$ it compares the edge ceiling with the lower bound in [the angular count](FREEDOM.md#4-a-lower-bound-from-all-directions). Of 785 unordered lists, only the following [eleven](CHECKS.md#check-starts) survive.

| Rays | Two-parameter sizes | One-parameter sizes | Edge ceiling | Possible basis counts |
|---:|---|---|---:|---|
|28|3,3,3,3,3|10|49|14|
|29|3,3,3,3,11|3|50|14|
|29|3,3,3,3,5|9|50|14|
|29|3,3,3,3,4|10|51|14|
|29|3,3,3,3,3|11|52|14,15|
|30|3,3,3,3|3,3,9|53|14|
|30|3,3,3,3,12|3|53|14,15|
|30|3,3,3,4,4|10|53|14,15|
|30|3,3,3,3,4|11|54|14,15,16|
|30|3,3,3,3,5|10|54|14,15,16|
|30|3,3,3,3,3|12|56|14,15,16,17|

## 4. Finishing by order

**The three rows containing a one-parameter three.** The edge ceiling in each of these rows is also a necessary lower bound. Therefore a one-parameter three cannot immediately follow a two-parameter three. In the two rows containing a large two-parameter block, the one-parameter three must immediately follow that large block and must end the construction. In the remaining row the two one-parameter threes must immediately follow the nine and be last. All three rows would begin with four consecutive two-parameter threes, impossible by Section 2.

**The other eight rows.** The sole one-parameter block must be last by Section 2. Among the first four two-parameter blocks at least one size must exceed three. Thus the fifth two-parameter block has size three or four, and just before it $s=16$ or 17.

* At $s=16$ we have $e\le21$, so $g\ge7$ and $g+i\le14$. But (2) and $2b\le g$ give $g+i\ge 3g-2\lfloor g/2\rfloor\ge15$.
* At $s=17$ the fifth size is three. Now $e\le24$, $g\ge4$ and $g+i\le13$. By (2), $3(g-b)\le13-b$, so $g-b\le4$. Inequality (1) gives $3t\le 2e-34+g-b\le18$. Thus $T-t\ge8$. But $i\le9$, $b\le3$. If $i=9$ then $b\le2$, giving a right side of at most $13+8+2=23$ in (3). At $i\le8$ it is at most $11+8+3=22$. Neither reaches 24.

This proves the cost bound. The [leading-monomial argument](FREEDOM.md#1-why-at-least-one-polynomial-must-survive) saves one degree of freedom. A [second computation](tools/startcheck.py) enumerates ordered histories directly. To check both parts run `python3 -B reproduce.py freedom starts`.
