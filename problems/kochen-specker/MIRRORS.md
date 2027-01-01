# The nine mirror planes have minimum 31

**Theorem.** Take any finite set of real lines through the origin in three dimensions. Suppose there is one orthonormal coordinate frame in which **each line has a zero coordinate or two coordinates of equal absolute value**. If there are at most 30 lines then they have a Kochen–Specker colouring.

The [31 rays](UPPER.md) meet this condition. So the minimum in this class is exactly **31**. In particular a smaller counterexample needs a ray with three nonzero, pairwise different absolute coordinates in **every** choice of frame. Which ray does the job can depend on the frame.

The nine planes are the three coordinate planes and the six planes $x_i=\pm x_j$ for $i<j$. For example, one can take any number of different slopes in $(0,1,t)$ and $(1,1,s)$, permute coordinates and change signs freely. The slopes are arbitrary real numbers. There is no height bound or common alphabet.

The proof below is computer assisted. It reduces the continuous freedom to paths of orthogonal projections. A path with a fixed starting point costs no unknowns. A path that starts anywhere but returns with the opposite choice costs just one quadratic equation.

## 1. Which bases can occur?

Assume a counterexample with as few rays as possible within these planes. A basis means three mutually perpendicular rays. A colouring must mark exactly one member of each basis and never mark both members of a perpendicular pair. Every ray lies in some basis, since otherwise we could restore it unmarked after deletion. Every ray has at least three neighbours, since one with just its two partners could be marked last if needed.

Call the nine normals to the planes **poles**. They are the three axes $e_i$ and the six diagonals with one zero and two entries of magnitude one. Opposite vectors mean the same ray throughout. Write $d$ for one of the four sign vectors $(1,\pm1,\pm1)$. There are three kinds of special full-support rays, displayed for $i=1$. Permute positions for the other two choices of $i$.

| Ray | Coordinates |
|---|---|
|$r_i(d)$|$(-2d_1,d_2,d_3)$|
|$u_i(d)$|$(d_1,-2d_2,-2d_3)$|
|$w_i(d)$|$(4d_1,d_2,d_3)$|

Every basis contains a pole, with just four possible exceptions

```math
 C(d)=\{u_1(d),u_2(d),u_3(d)\}.
```


To check this, first consider a basis with an axis. The two partners lie in its coordinate plane. Next suppose one member is planar and there is no axis in the basis. Both partners have full support. After choosing the zero to come first, and rescaling the partners, write them as $(s,a,b),(t,a,b)$. If $|a|\ne|b|$, both $|s|$ and $|t|$ are at most $\max(|a|,|b|)$, yet $st=-a^2-b^2$. Hence the planar member is a diagonal pole.

Finally suppose all members have full support. Each has two coordinates of the same absolute value. If two members can use the same two positions for these equalities, their signs in those positions have to agree up to a simultaneous change. Otherwise the dot product there vanishes and the remaining term is nonzero. But then their common normal has a zero. This also excludes any sign vector $d$ from such a basis, since it could use any two positions.

Thus all three exceptional positions differ. By sign changes and rescaling we can write the basis as $(a,1,1),(1,b,s),(1,t,c)$ where $s,t=\pm1$. Orthogonality gives

```math
 b=-a-s,\qquad c=-a-t,\qquad 1-a(s+t)-2st=0.
```

It follows that $s=t$ and $a=b=c=-s/2$, which gives the stated four bases after undoing the sign changes. In particular these four bases are disjoint.

### The fixed part and the pairs

Let $c$ be the number of these four bases present. Signed permutations act as all permutations of the four sign rays. Indeed the 24 signed permutations modulo overall sign act faithfully, since fixing the four rays fixes their pairwise nonzero inner products and hence fixes their relative signs. We may take the first $c$ in the order $+++,\ ++-,\ +-+,\ +--$.

Call the following rays, when present, the **core**.

* The poles and the four sign rays.
* All $r_i(d)$.
* The members of the $c$ present bases $C(d)$, and their mates $w_i(d)$.

Here the mate of a ray in a pole's plane means its perpendicular line within that plane. For $r_i(d)$ the mate is $d$, and for $u_i(d)$ the mate is $w_i(d)$. Both pairings use the diagonal pole perpendicular to $d$ with zero in position $i$. Presence of $r_i(d)$ requires both $d$ and that pole, because $r_i(d)$ has no other basis. Similarly $w_i(d)$ requires its mate and pole.

Every remaining ray belongs to precisely one of the nine planes, so it must occur in a pair of mates with the corresponding pole present. Both mates lie outside the core. This includes a pair $u_i(d),w_i(d)$ when the whole triple $C(d)$ is absent. Call these disjoint pairs **free pairs**, and let $g$ count them. All the bases apart from core bases now have the form “one free pair and its pole”.

## 2. Rays that cannot be omitted

Mark the non-axis rays in one pair of opposite closed octants with signs $d$. The marks are independent because two such rays have a common nonzero coordinate and their signs can be aligned. Each basis meeting a coordinate plane, apart from the axes themselves, is hit once. A basis through an axis has two planar partners splitting the octants between them. A basis with just one planar ray uses two octants for that ray and one each for the others. The only full-support basis missed by this choice is $C(d)$.

If $C(d)$ is absent the three axes must therefore be present. For each $i$, now mark $e_i$ and clear all its perpendicular neighbours. Bases through the axis stay covered, and so do the other bases with an axis and planar partners. Among the rest, the only possible loss comes from clearing the diagonal with zero at $i$ and the signs of $d$ elsewhere. Thus this diagonal too must be present.

Include these mandatory poles for each missing $C(d)$, and include each present $C(d)$. Write $F$ for the union, and $f=|F|$.

| $c$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $f$ | 9 | 12 | 14 | 15 | 12 |
| largest possible $g$ from $f+2g\le30$ | 10 | 9 | 8 | 7 | 9 |

## 3. Twelve ways to start

Choose an index $i$ and a sign vector $a$. Make the following choices on the core and restrict to the rays actually present.

1. Mark $e_i$, and mark the two diagonals whose zero is **away** from position $i$ and whose remaining signs agree with $a$ up to overall sign. Call the other six poles active.
2. Mark $a$. Mark $r_t(d)$ when $d\ne a$ and its pole is active.
3. Mark $u_i(d)$ from each present $C(d)$. Mark $w_t(d)$ belonging to such a triple when $t\ne i$ and its pole is active.

These choices already colour the entire core. One can check the pairs by dot products and the bases by the classification in Section 1. The [checker](tools/mirrors.py) does this also on the maximal core for each of the 60 cases. Only the marks on $r,u,w$ can interfere with active free pairs. A pole is perpendicular to a free ray only in its own plane. A full-support ray in the nine planes perpendicular to a sign vector must have its exceptional coordinate of magnitude twice the other two, and a planar one must be a diagonal. Call the potentially interfering marks **anchors**.

A free pair with a marked pole gets two zeros. At each active free pair we must choose one of two rays, with a prohibition for each perpendicular pair of choices. This is a Boolean formula with two literals per clause. If choosing $x$ rules out one member of the pair at pole $p$, it forces the other member

```math
             y\ \parallel\ (p\cdot p)x-(p\cdot x)p.
```

Indeed the ruled-out member is $p\times x$ up to scale. If $x$ were parallel to $p$ this would be ambiguous, but neither an anchor nor a free ray is a pole. Two distinct pairs at one pole have no contact. For perpendicular poles $p,q$, a step from the plane of $q$ to that of $p$ would have $p\times x$ parallel to $q$, again impossible for a free pair.

## 4. Why seven active pairs are safe in the absence of anchors

A two-choice formula without units is inconsistent only when some choice and its opposite can each force the other. To see this, join mutually reachable choices into components of the directed implication graph. Negation reverses all implications. If no component equals its opposite, taking a choice to be true when its component comes later than its opposite in a topological order satisfies every implication.

Suppose at most seven active pairs are inconsistent. Within a contradictory component take the shortest path from any choice $x$ to its opposite. Before its last step there is no repeated pair. A repeated choice deletes a loop, and a repeated pair with opposite choices yields a shorter path inside the same component. The last choice before returning to the original pair must be perpendicular to $x$.

By signed permutations it suffices to use one set of six active planes. List all words of length at most seven in their poles, with successive poles distinct and nonperpendicular, also from last to first. The word records the pairs up to but excluding the return. In the initial plane choose a coordinate vector $u$ in that plane and put $v=p\times u$. The starting ray has the form $u+tv$. The omitted ray $v$ is itself a pole. Projection along the word gives $z+tw$ at the last pair. Hence

```math
             (u+tv)\cdot(z+tw)=0.
```


There are 13,120 words. None gives the zero polynomial. For each real root keep only paths using distinct legal pairs. Start again from the opposite initial choice. Every contradiction must have a return path. It suffices to follow implications until a choice is perpendicular to an earlier one, discarding loops and allowing at most seven distinct pairs across both walks. A repeated pair in the opposite state is already detected by the perpendicularity with the choice preceding that repetition. No such return is possible.

Two calculations check this.

* [Polynomial reduction](src/shortmirror.py) works modulo each irreducible quadratic, handling its two roots together. Projection between planes with nonperpendicular normals is invertible on those planes, so an irrational initial direction stays irrational. The test visits 4,166 admissible first paths with conjugates grouped.
* [Radical arithmetic](tools/mirrorseven.py) uses the other coordinate chart and checks the two real conjugates separately. It divides projective coordinates by a nonzero entry using its conjugate. It propagates all implications among the known pairs to closure before adding a new pair. After adding a pair it checks all earlier choices against both members. If two choices would force opposite members, this reveals the clash even when the pair was added only once. There are 7,468 first paths, of which 6,604 are irrational, and 60,664 closure calls. No geometric input file is needed.

If just two poles are active among the pairs, any number of pairs can be handled without anchors. Each member has at most one perpendicular ray among the pairs at the other pole. Regard pairs as vertices and prohibitions as edges. Each vertex has degree at most two. Direct each path or cycle so each vertex receives at most one edge, and choose at that vertex a value satisfying the incoming prohibition. The same argument covers a single pole.

## 5. Conflicts starting at an anchor

When the formula on free pairs is consistent, the only obstruction to extending the core is a conflict of implications from its marks. Indeed, propagate all forced choices. If there is no clash, the residual formula is a subformula of the original consistent formula and no forced choice conflicts with a remaining free variable. In a clash, reverse and negate one of the two implication chains. This gives a single chain from an anchor to a choice perpendicular to an anchor. The anchors can be the same. Stop earlier if the chain itself marks two perpendicular rays. Repeated identical choices can be removed and the first repeated opposite is already a clash.

Consequently every obstruction of this kind is found by projecting from each possible anchor through successive active planes. Keep both members and the pole of each free pair encountered. For an endpoint anchor keep also the companions required in Section 1. Remove $F$, which is paid for in advance. The remaining set of rays is the **support** of the conflict. Discard supports that exceed the remaining $30-f$ places. The calculation only uses integers. The starting anchors are integral, and crossing a primitive vector with a pole increases its largest absolute entry by at most a factor of two before normalization.

| $c$ | Choices up to symmetry | Distinct supports summed over the twelve choices |
|---|---:|---:|
|0|1|15,192|
|1|3|11,445|
|2|4|4,936|
|3|3|2,310|
|4|1|2,976|

The [first calculation](src/faces.cpp) crosses twice and traverses all orientations separately. The [second](tools/mirrors.py) projects, computes the mate, pays for each pole immediately and uses symmetry. It compares the actual lists as sets of sets of rays.

## 6. When some orientations might fail without an anchor

First consider all orientations for which the anchor argument is guaranteed. There is a short list of exceptional cases where we must allow some orientations to be discarded.

* With at most seven free pairs no orientation can fail on its pairs alone. This covers $c=3$. If $c=4$ and $g\ge8$, there is room for at most two poles since the twelve mandatory rays have full support. Section 4 applies.
* If $c=0,\ g=10$, at most one ray beyond the nine poles and the free pairs is left for the core. An anchor $r$ would require a sign ray as well. Thus there are no anchors. Each pole is active in eight of twelve orientations, so some orientation has at most six active pairs.
* For $g=8$ an orientation can be discarded only where **all** pairs are active and there are at least three distinct poles among them. For each subset of three to eight poles intersect the lists of orientations in which they are active. This gives 95 distinct nonempty sets of orientations to discard. Every free pair in a support for a retained orientation must be active in all discarded orientations.
* For $g=9$, if there are nine different poles, just six pairs are active at once. Otherwise pick a repeated pole. Keep the four orientations marking that pole. Each has at most seven active pairs. There are nine such tests, one per possible repeated pole.

In the last two tests allow at most $30-f-2g$ core rays beyond $F$ in the union of the supports. This is important even when some of the free pairs have yet to be used. For every one of the exceptional tests the retained orientations admit **no** joint supports within budget. There are 95 tests each for $c=0,1,2$ with $g=8$, and nine each for $c=0,1$ with $g=9$.

## 7. Finishing the finite calculation

For each required orientation we need at least one support in the proposed set. Starting with $F$, pick an orientation not yet covered. Add each possible support in turn, pruning unions too large to fit. If one possible enlargement contains another, the smaller enlargement already covers every eventual superset of the larger. This justifies keeping inclusion-minimal enlargements at each step.

For the ordinary case requiring all twelve orientations, 260 unions suffice to cover all possible counterexamples. The table gives the result of the specified branching order. These counts describe a cover and need not be an invariant of the order.

| $c$ | 27 rays | 28 rays | 29 rays | 30 rays |
|---|---:|---:|---:|---:|
|0|0|0|0|0|
|1|8|23|18|18|
|2|2|2|38|145|
|3|0|0|0|6|
|4|0|0|0|0|

Every union lies entirely in the 49 directions of the integer box of height two. Enlarge this box by the twelve rays $w_i(d)$ to form a pool of 61 rays. The pool is closed under taking mates in any of the nine planes, by the list in Section 1 and the planar pairs of slope 2. In particular every pair with one member outside the pool has both members outside. There is room for at most one such pair. Each member needs a third neighbour in the pool, in addition to its pole and its mate. For each pole $p$ and each prospective third neighbour $v$ in the pool, take $p\times v$, find its mate, and check that both have the required contacts. Just six possible outside pairs remain.

Extend each union to 30 rays from the pool, with or without one such pair. Smaller extensions inherit colourings from these. There are 76,041 distinct extensions. Every one has a colouring, checked against all pairs and all triples reconstructed by integer dot products. The same routine rejects the 31-ray example and accepts all 31 single deletions. This contradiction proves the theorem.

## Reproduction

Run `python3 -B reproduce.py mirrors`. The [joint calculation](CHECKS.md#check-mirrors), [polynomial test](CHECKS.md#check-mirror-poly) and [radical test](CHECKS.md#check-mirror-radical) are short enough to inspect. The proof uses no external data or other exclusion results.
