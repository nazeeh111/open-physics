# A forbidden mark needs nine other bases

**Result of the audit.** I verified the three angular tables of [the public eight-context argument](https://github.com/bwesterb/ks/blob/e23bea97cb807968292bdbf15cf9e670e4799213/robot-research/math-model/zero-arcs/027b-eight-contexts.md) with a separate interval calculation. I then repeated the [sign exclusion](https://github.com/bwesterb/ks/blob/e23bea97cb807968292bdbf15cf9e670e4799213/robot-research/math-model/zero-arcs/027c-nine-required.md) with a different enumeration. Both checks pass. This is a computer-assisted result over the reals.

**Theorem.** In a finite family of real rays in three dimensions suppose at most eight required bases avoid a given ray $v$. There is a colouring marking $v$ that respects every perpendicular pair and hits all required bases. The ray can be added if necessary.

The [ten-base example](AUDIT.md) therefore leaves just **nine or ten** as the least number of required bases away from a ray that can forbid its mark. In an uncolourable family with $T$ required bases each ray occurs in at most $T-9$ of them. In particular a system with eleven bases is flat, meaning no ray occurs in three of them.

## 1. At most one contact between disjoint bases

Set $v=1$. Its perpendicular neighbours are now zero. Ignore bases through $v$, which have been met. Each remaining base has two or three eligible members, called its active context. A context with two members spans $v$, since its omitted member is perpendicular to $v$. Two contexts of size two with a common member would have to be identical. Its mate is determined by projecting $v$ perpendicular to that member. We take distinct original bases, so this cannot happen.

Call a perpendicular pair of active rays in disjoint original bases a contact. Two disjoint bases have at most one contact. Two contacts would give a four-cycle, or a common perpendicular already in both bases. Count each distinct pair of rays used as a contact only once, even when there are several choices of bases.

Choose an arbitrary subset of the active rays. If this subset hits all the contexts and contains no contact, a full colouring exists. To see this, rank its members above the others, breaking ties with a single order, and give each context its highest-ranked member as winner. Visit the winning rays from lowest rank to highest, keeping a ray if no previously kept ray is perpendicular. If some base is missed, its winner $y$ was stopped by a lower-ranked winner $x$. The two bases cannot be disjoint. They cannot meet at $x$, which would hit both, or at $y$, which would outrank $x$ in its own base. If they meet elsewhere the common perpendicular of that shared ray and $x$ puts $y$ into the base won by $x$. This too is impossible. Add $v$ to the resulting marks.

## 2. A random subset on a circle

Use unit representatives with positive dot product with $v$. Write $c=(v\cdot x)^2$ for the squared height of $x$. Active heights belong to $(0,1)$ and sum to one in each context. For perpendicular active rays of heights $c,d$ the projected directions in $v^\perp$ are separated by an angle $\pi D$, where

```math
 D(c,d)=\tfrac12+\frac1\pi\arctan\sqrt{\frac{cd}{1-c-d}} .
```

This follows by cancelling the vertical dot product. At $c+d=1$ use 1. For bounding purposes extend the formula to the two axes by $1/2$, including their outer endpoints.

Each table specifies rows of weight $p$ summing to $P$. Pick a row with probability $p/P$, ignoring zero weights, then a uniform azimuth. Select $x$ if the azimuth lies within an angle $\pi w(c)/p$ of its projection. The table gives $w$ by linear interpolation at multiples of $1/48$, zero below the indicated activation threshold. Its values lie in $[0,p]$.

For a contact write $s=w(c)+w(d)$. The chance of selecting both endpoints, multiplied by $P$, is at most the sum over active rows of

```math
                     \max(0,(s-pD)/2,s-p).
```

Indeed the two routes around the circle give upper bounds $(s-pD)_+/2$ and $(s-p(2-D))_+/2$ on the corresponding weighted overlaps. Here $x_+=\max(0,x)$. Their sum is the displayed maximum.

Write $U(c)$ for the sum of the widths $w(c)$, and $Q(c,d)$ for a certified upper bound on the overlap sum. Let $B$ be the minimum of $U(c)+U(d)-Q(c,d)$ for pairs of heights summing to one. Let $L$ be the minimum of $\sum U-\sum Q$ on triples summing to one, using all three pairs in the second sum. The first two terms of inclusion-exclusion make $B/P,L/P$ lower bounds on coverage of the two kinds of context. Put $C=\max Q$.

Pad to eight contexts if necessary using new generic bases avoiding all contacts and coincidences with previous rays and bases. If no colouring marks $v$, Section 1 and the union bound give

```math
                (8-b)L+bB-mC\le7P,
```

where $b$ counts contexts of size two and $m$ counts distinct contacts.

### Checking the continuum between the knots

The [interval verifier](tools/arcs.py) uses the pinned integer data only. Interpolate $Q$ on triangles cut out by grid lines of constant $c,d,c+d$. On each segment with fixed $c+d$, the function $D$ is concave by the product $cd$ and the increasing concave functions square root and arctangent. Lowering the extreme endpoint values preserves concavity. The overlap bound is convex along the segment with fixed active rows. Its endpoints have at least one height on a grid line. It is enough to check an edge with fixed $c$ by symmetry. Counting a vanishing width at its activation threshold can only enlarge the bound. When a row activates at the upper endpoint of an edge inside the domain, the next edge tests that endpoint with the row included. If an edge has already reached $c+d=1$, a newly activated zero width gives zero overlap there for positive heights.

For $c>0$, over a subinterval $l\le d\le h$ the derivative has the lower bound

```math
 \frac{\partial D}{\partial d}
 =\frac{\sqrt c}{2\pi(1-d)\sqrt{d(1-c-d)}}
 \ \ge\ \frac{\sqrt c}{2\pi(1-l)\sqrt{h(1-c-l)}}.
```

Use this slope from a lower enclosure of $D(c,l)$. The resulting overlap bound is a maximum of affine functions in each row. Test its sum against $Q$ at the two ends, bisecting whenever necessary. At $c=0$ take the constant $1/2$. The inverse tangent is enclosed by [integer interval arithmetic](tools/shares.py). On a triple of heights, the three substitutions into $Q$ induce the same triangular grid, so the extrema defining $L,B,C$ can now be taken at knots.

The [new calculation](CHECKS.md#check-arcs) needed at most ten bisections in depth. For $b=0,1,2,6,7,8$ the inequalities require more than the 28 available contacts. For $b=3,4,5$ they require at least 27, 26, 27 respectively. Padding a smaller problem could have given at most 21 contacts.

## 3. Using the missing contacts

Among any four pair contexts, some two have no contact. Write each active ray in the form $(z,1)$ with $v$ vertical. In a pair, the two planar vectors are $z,-z/\|z\|^2$. If two pairs touch, their four mutual scalar products in space are nonnegative. For the contacting unit vectors $x,y$, the other options are positive multiples of $v-(v\cdot x)x$ and $v-(v\cdot y)y$. The last scalar product has sign given by $1-(v\cdot x)^2-(v\cdot y)^2$.

Suppose all four pairs touch each other. The four planar lines are distinct, since otherwise the two pairs would lie in one plane and a contact would identify rays. In the convex hull of the eight vectors every vector has its mate's supporting line, since all planar dot products are at least $-1$. The origin is interior. A contact gives a common supporting line for one option and the mate of the contacting option in the other pair. No third vector lies between them. An interior point of that face has a unique supporting line, so its mate would be the same vector as the mate already used to define the support. Thus two contacting lines must be consecutive around the projective circle. Four lines cannot all be pairwise consecutive.

For five pairs at least two of the 28 contacts are lost, excluding $b=5$. Suppose two active contexts share a ray $x$. This uses the entire remaining allowance for missing contacts outside the pair-pair omissions just found. If $x$ touches an active ray in another context, that same contact is counted twice by context pairs. This is impossible. Otherwise choose $x$ and solve the other six contexts by the padding argument. Thus active contexts are disjoint. If two pair contexts share only a horizontal completion, there are no perpendicular cross pairs between their active members, as used above.

After discarding a context if needed, four patterns suffice. Number the pair contexts from 0.

| Pattern | Pairs | Triples | Missing contacts | Surviving sign assignments as triples are added, starting with none |
|---|---:|---:|---|---|
|A|3|4|none|3, 48, 95, 32, 0|
|B|3|5|01|8, 346, 2,259, 1,589, 21, 0|
|C|4|3|01|37, 163, 14, 0|
|D|4|4|01 and 23|63, 1,340, 841, 2, 0|

With three pairs, discard a full triple involved in the sole omission if possible, giving A, or use B. With four pairs there is at least one pair-pair omission. If it is the only such omission discard one full triple to obtain C. If there are two such omissions, either they are disjoint, giving D, or deleting their common endpoint gives A.

## 4. Checking the signs

Between any two contexts take the rectangular matrix of signs of cross dot products. It has one zero exactly when there is a contact. Each row and column has a plus, since $v$ expands with strictly positive coefficients in every context. When columns form a full basis, the entrywise products of two rows must include both signs by orthogonality, and similarly with rows and columns exchanged.

Between pairs there is at most one nonpositive entry. Write their chosen representatives as

```math
 \cos a\,v+\sin a\,u,\quad \sin a\,v-\cos a\,u
```

and similarly for an angle $b$ and direction $w$. Both angles are strictly between zero and a right angle. By interchanging labels assume $u\cdot w\ge0$, making the diagonal positive. If both off-diagonal entries are nonpositive, $u\cdot w$ is at least both $\tan a/\tan b$ and its reciprocal. Equality everywhere would make the two pairs coincide.

For every three contexts $A,B,C$ with $B$ full, the actual matrices of dot products satisfy $M_{AB}M_{BC}=M_{AC}$. Thus, entry by entry, the three products and the negative of the result are either all zero or include both signs.

The [independent enumeration](tools/contexts.cpp) first makes all small sign matrices satisfying these rules. It reduces the patterns between pairs by flips and every permutation preserving the prescribed omissions. It orders the columns of the first pair-to-triple matrix of each new triple. The profiles of triples against the pairs can be tried in sorted order, allowing equality. The remaining tests use compatibility tables for every new matrix, checking each available middle basis and rejecting four-cycles on insertion of each edge. The [counts](CHECKS.md#check-contexts) refer to these symmetry conventions. Every last count is zero, proving the theorem.

## 5. An additional restriction for searches

Take the full graph of an uncolourable set, counting every geometric triple as a basis. Let $v$ belong to $T-9$ bases. The nine bases away from $v$ are all necessary to forbid its mark. Pick a ray $x\ne v$ that belongs to a basis and is not perpendicular to $v$. Suppose all its shared basis partners not perpendicular to $v$ occur in a single basis through $x$, with the empty set allowed. Then $x$ must have an extra neighbour that is not perpendicular to $v$.

Indeed omit the indicated basis. By the theorem, mark $v$ and meet the other requirements. If the omitted basis is missed, mark $x$ and clear its neighbours. Without the claimed extra neighbour, every cleared mark would have been a private basis partner of $x$. Every basis of such a partner now contains the marked $x$, so this would be a colouring of the original system.

In particular let $x$ be private with a single extra neighbour $y$. No ray of multiplicity $T-9$ can be adjacent to $y$ in an eleven- or twelve-basis system. Otherwise that ray can serve as $v$, since a further contact with $x$ would put the extra edge $xy$ in a triangle.

To replay, obtain the `arcs` inputs and run `python3 -B reproduce.py nine`. Source data and the proof status of the wider search are separated in the [audit](AUDIT.md).
