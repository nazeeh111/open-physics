# How far a smaller set would have to move from the cube

Fix any orthonormal coordinate frame. Take the 49 directions through nonzero lattice points of the box $[-2,2]^3$, identifying proportional vectors. Call this set $H$. A simple test for membership is that a representative can be rescaled to an integer vector of maximum absolute entry at most two. A direction outside $H$ can have **any real coordinates**.

**Theorem.** The minimum cardinality of a Kochen–Specker set with at most six directions outside $H$ is **31**. Consequently any smaller example has at least seven directions outside this box in **every** frame. In particular a 30-ray set cannot keep even 24 of the Conway–Kochen rays and change the rest arbitrarily.

The [next step](OUTSIDE7.md) proves the same result with **seven** exceptions.

The [31-ray example](UPPER.md) is contained in $H$. This note proves the lower bound. The proof is computer-assisted. The two nonfinite parts are a geometric rule that recovers directions and an analysis of what can happen when the rule stops.

## 1. Why only a few genuinely free cases remain

Suppose a smaller example exists and delete rays until it is inclusion-minimal. Write it as $C\cup X$, with $C\subseteq H$ and $X$ disjoint from $H$. Put $k=|X|\le6$. Every ray belongs to a basis and has at least three neighbours in the graph of perpendicularities. Otherwise it could be coloured last. Any two distinct rays determine their unique common perpendicular by a cross product. This excludes four-cycles, even with chords.

**Starting with all of $H$**, add a ray of $X$ whenever it has two neighbours among the directions already available. This use of all 49 rays is deliberate. It can only increase the number of directions determined by the rule. Write $Y$ for the added directions, $W=X\setminus Y$ for those left over, and $K=C\cup Y$. The order of additions cannot change the final sets, since each allowed addition remains allowed.

If the rule stops, every remaining ray has at most one neighbour in $H\cup Y$. It therefore has at least two neighbours in $W$. On at most six vertices this is restrictive. In particular $W$ cannot have one, two or four vertices. A graph of minimum degree two on four vertices contains a four-cycle. The only possible nonempty sizes are three, five and six.

We call a new ray **high** when it has at least two neighbours in $H$. There are just 300 possible high rays. A direct calculation checks that none has both three neighbours in $H$ and an orthogonal pair among them. A new ray therefore cannot be isolated from the other new rays, since it would either fail the degree test or belong to no basis. This fact also has a useful converse for colourings. Any colouring of any subset of $H$ extends over **one** new ray. Leave it unmarked if it is in no basis. Otherwise it has only its two basis partners as neighbours, and it can be coloured last.

The proof first handles $W=\varnothing$. Sections 4 to 6 then treat the residual sizes in increasing order, using the result for fewer than $k$ new rays. The induction is on inclusion-minimal counterexamples. In particular, after deleting $W$, the remaining set has a colouring.

## 2. The case of determined coordinates

If all new rays are high, the set is contained in the fixed pool

```math
           H\ \cup\ \{a\times b:a,b\in H,\ a\ne b\}.
```

Its 349 distinct directions reduce to 121 after repeatedly deleting any ray with fewer than three neighbours or no basis. Any minimal counterexample survives each deletion. There are 402 edges and 74 bases left. The [finite checker](tools/shellhost.py) constructs this pool and checks [a proof](cert/shell/core.rup.xz) with 198,202 reverse unit propagation steps, by [the same argument as for the five labels](FIVE.md#the-finite-proof). The [execution](CHECKS.md#check-shellhost) checks all subsets of at most 30 vertices.

Otherwise, consider the graph of the new rays alone. Give each vertex a label 0, 1 or 2 according as it has no, one or at least two contacts with $H$. Use every graph with no four-cycle, with no isolated vertex and with enough neighbours for the degree and basis requirements. In particular, a vertex labelled 0 needs an internal triangle and three neighbours. A vertex labelled 1 needs two neighbours. If it has no internal triangle, it needs at least one neighbour having an old contact as well.

Determine the positions in any order allowed by Section 1. A vertex with two positioned neighbours has a unique candidate. With one positioned neighbour and one required old contact, try all 49 possible old contacts. With a high vertex and no positioned neighbour try all 300 possibilities. Enforce the graph, distinctness, labels, degrees and basis incidences, allowing all old rays. The only geometric symmetries used are signed permutations of the three coordinates. Every one of them preserves $H$. In particular, the first high ray need only run over one representative of each of its orbits.

| Number of new rays | Mixed cases tested by coordinates up to signed permutations | Verification |
|---:|---:|---|
| 1–2 | 0 | The degree condition forces all to be high. |
| 3 | 10 | [Complete list](CHECKS.md#check-bridge3) |
| 4 | 58 | [Complete list](CHECKS.md#check-bridge4) |
| 5 | 631 | [Independent enumeration](CHECKS.md#check-outer5-verified) |
| 6 | 6,423 | [Independent enumeration](CHECKS.md#check-outer6) |

For three new rays a low ray is adjacent to the other two and has one old contact. It is determined once one high direction is known. For four new rays and two high ones, the other two must be adjacent since otherwise there is a four-cycle. Each of these two touches a high ray and either an old ray or the other high ray. The case of three high ones follows by taking the common perpendicular of two of them. With a single high ray the three remaining rays have to form a triangle. Indeed, if they form a path, its ends must both touch the high vertex, giving a four-cycle. An isolated vertex among the three cannot reach degree two. Of the 58 determined cases, 23 have just one high ray. There is also a direct argument covering all such triangles, including the undetermined cases. The triangle has at most one edge to the high ray, since two edges together with two edges of the triangle would give a four-cycle. Two of the triangle's vertices therefore have just one external contact apiece, both in $C$. If either contact could be left unmarked in a colouring of $C$, extend that colouring over the high ray and mark the corresponding vertex of the triangle. This gives a colouring of the whole set. The two distinct old contacts would both have to be permanently marked in $C$, excluded by item 3 of Section 3. This argument works even if the third triangle vertex touches both an old ray and the high ray.

For each of these four sizes, [one program](src/outergraphs.py) lists graphs in order of increasing degree and [another](tools/outer.cpp) orders them oppositely, breaking ties by the largest adjacency row sequence. Both use all permutations inside degree classes, then all graph symmetries for the three labels. This loses no labelled graph up to isomorphism. The [coordinate producer](src/external.cpp) and the reader agree byte for byte on the final lists. With five new rays, 66 of 73 labelled shapes have all positions determined by the rule. With six, 383 of 422 do. Those counts include shapes with no realization. All final coordinates are integers obtained by primitive cross products.

For **each** surviving set $X$ check that $C\cup X$ has a colouring whenever $|C|\le30-k$. The certificate method is described in Section 7. The [five-ray calculation](CHECKS.md#check-bridge5) was also checked with [a separate full-family cover](CHECKS.md#check-outercheck). The [six-ray check](CHECKS.md#check-bridge6-last) reuses the independently generated coordinate list.

## 3. What a small subset of the box can force

Here are the finite facts used for the remaining cases. A ray is **fixed** if its colour is the same in every colouring. A pair is **unavoidable** if every colouring marks at least one of the two.

1. Through 24 rays in $H$, no ray is always marked. Through 25 there is just one possible set with an always-marked ray up to signed permutations. It has eight colourings. Exactly one ray is always marked. Every perpendicular pair of permanently unmarked rays in it has its normal in $H$. For any four distinct rays other than the fixed mark, paired off in any way, there is a colouring that avoids marking both members of either pair.
2. Through 24 rays in $H$, there is no perpendicular pair of permanently unmarked rays. There are no four distinct $a,b,c,d$ for which **all four** pairs $ac,ad,bc,bd$ are unavoidable.
3. Through 27 rays in $H$ there cannot be two permanently marked rays. The same holds after adjoining any one of the pairs or triples of new directions specified below, using 27 for the **total** size.

For the exceptional pairs and triples of item 3 take sets $D$ of two or three directions outside $H$, all determined by the rule, for which every member of $D$ has degree at least three and lies in a basis of $H\cup D$. For two directions there is just one possibility up to signed permutations,

```math
                 (1,-4,-2),\qquad(2,-1,3).
```

For three there are 12 possibilities, the ten mixed cases and two all-high cases. The pair is checked by direct enumeration. For the triples run the independent enumeration of Section 2 including the all-high case.

Here is how the finite checks establish the facts.

* To test that a particular ray can be left unmarked, require its omission from every marking. The [omission proof](tools/outercheck.py) gives one possible exceptional set through 25 over all six positions of a distinguished old ray up to symmetry. In the sorted list of primitive vectors, first nonzero entry positive, the set has membership mask 62057566817821. A mask is the sum of $2^i$ over its zero-based indices. The fixed mark is the first ray, $(0,0,1)$. Directly choosing one member of the first still-unmet basis checks the eight colourings and all 31,878 ways to choose two disjoint pairs among its other 24 members.
* To detect a fixed zero, require a mark on the specified ray when it belongs to the subset. To detect an unavoidable pair require **both** rays unmarked. Checking all positions and using the 24 projective symmetries of $H$ gives [132 possible small obstructions for a fixed zero and 84 for an unavoidable pair](CHECKS.md#check-left6a), counting records with their specified positions. For a proposed simultaneous obstruction, the union of the corresponding records must fit within 24 positions. The [checker](tools/left6.py) tests all such unions.
* For two fixed marks at total size 27 in $H$, the [first check](tools/shells.py) appends a prohibition on marking both specified rays. It adds no new basis. All 59 nonperpendicular pair types are covered. With a new pair or triple, [the second check](tools/left6.py) and [the single-ray covers](tools/outercheck.py) test each specified mark by itself. No two possible obstructions for different specified rays have union size at most 27. See the [pair](CHECKS.md#check-outercheck) and [triple](CHECKS.md#check-left6b) checks. This is a joint test of the supports, even when both marks are individually possible.

## 4. Three undetermined rays

They must form a triangle, each touching exactly one vertex of $K$. Their three contacts in $K$ are distinct. Otherwise one of those contacts would be the third member of the triangle. Every colouring of $K$ must mark all three contacts. If a contact is unmarked, simply mark its neighbour in the free triangle.

Remove from $Y$ any ray that has fewer than three neighbours or no basis in $K$, continuing while possible. All colourings of the smaller set extend across each deletion in reverse order. Thus **every fixed mark retained by the smaller set stays fixed**. There cannot be a single surviving new vertex by Section 1.

If two new vertices survive they constitute the pair in Section 3. If three survive, none was deleted, so they are determined as before. In either case at most one mark can be fixed in the smaller set. At most one new vertex was removed, whereas among the three contacts at least two survive. This is impossible.

If no new vertex survives then every colouring of $C$ extends to $K$. With $|Y|\le1$ at least two of the required fixed marks are old, violating item 3. With $|Y|=2$ the old set has size at most 25. It must have a fixed mark, so it is the unique set from item 1. Both new vertices must also be fixed marks, hence are nonperpendicular. Each must belong to a basis or it could be unmarked freely. Its two basis partners are therefore permanently unmarked old vertices. Their normal is in $H$, a contradiction.

Finally, with $|Y|=3$, there are at most 24 old vertices. No old ray can be a fixed mark. All three new directions would have to be fixed marks, pairwise nonperpendicular. Again each would be the common perpendicular of two permanently unmarked old rays. Item 2 excludes even one such pair.

## 5. Five undetermined rays

A graph on five vertices of minimum degree two and without a four-cycle is a five-cycle or two triangles with a common vertex. To see this, a chord of a five-cycle creates a four-cycle. If there is a triangle, each of the other two vertices has at most one contact with it. The two must be joined and must contact the same triangle vertex to avoid a four-cycle.

In a five-cycle every ray would need a basis with its one contact in $K$ and one adjacent cycle ray. The resulting cycle edges would be disjoint, since a vertex has at most one external contact and two rays determine their common perpendicular uniquely. They cannot cover an odd cycle.

In the two triangles let $p$ be their common vertex. Unless $p$ has an external neighbour $w$ that is always marked, we can mark $p$ and finish. Here $|Y|\le1$. When $|Y|=1$, every colouring of $C$ extends over that new ray and $|C|\le24$. No old mark is fixed. The single new ray cannot itself be forced since it would need two permanently unmarked old partners, excluded by item 2.

When $Y$ is empty, the set $C$ must be the unique 25-ray example. The four remaining vertices of the two triangles have four distinct external contacts, all different from $w$. Any two share the neighbour $p$, and sharing a further contact would give a four-cycle. No contact can be shared with $p$ itself because the relevant triangle already supplies the common perpendicular. Pair the four contacts according to the two triangles. By item 1 a colouring exists that does not mark a whole pair. It extends by leaving $p$ unmarked and choosing an available ray in each triangle. The two choices are compatible.

## 6. Six undetermined rays

Now $K=C$ has at most 24 rays. There are four possible internal graphs.

* **Six-cycle.** A basis through a cycle vertex has to use one adjacent cycle vertex and one external contact. These pairs form a perfect matching. Mark alternating vertices around the cycle and omit both members of any matched edge whose old contact was marked. This meets every new basis.
* **Two triangles, with either no joining edge or one joining edge.** In each triangle take the two vertices away from the joining edge, picking any two if there is no join. Each has just one old contact. If a contact on one side equals a contact on the other, leave that old ray unmarked by item 1 and mark the corresponding two triangle members. Otherwise all four contacts are distinct. If every cross-pair is unavoidable we contradict item 2. Leave some cross-pair unmarked together and again mark the corresponding triangle members. Check the joining edge $pq$ in both cases. If it forms a basis with an unmarked old ray $w$, replace the selected member of the first triangle by its joining vertex $p$. The only old contact of $p$ is then $w$, and $p$ is nonadjacent to the selected leaf of the second triangle. This meets the extra basis as well.
* **A triangle with a five-cycle sharing an edge.** Label its edges $01,02,14,25,34,35,45$. Vertex 0 needs an external basis, say on $01$ after reflection. Vertex 2 then needs one on $25$. Vertex 3 has only its triangle $345$ and one old neighbour. Leave that neighbour unmarked by item 1 and mark 3. On each of the two external bases, choose 1 and 2 respectively when the old member is unmarked. They are nonadjacent. No additional basis through an edge of this graph is possible since 0, 1 and 2 have already used their old contacts and the triangle's edges have unique common perpendiculars.

For completeness, a triangle-free graph on six vertices with minimum degree two and no four-cycle must be a six-cycle. Any fifth-cycle would require a sixth vertex adjacent to two cycle vertices, which gives a triangle or a four-cycle. A six-cycle admits no chord. With a triangle present, every outside vertex has at most one edge into it. The three outside vertices must induce a triangle or a path. For two triangles there is at most one cross-edge. In the path case the ends must meet distinct vertices of the first triangle. The middle cannot have a contact, since it would give a triangle across a shared vertex or a four-cycle. This gives the last displayed graph.

## 7. Independently checkable covers

The finite arguments in Sections 2 and 3 have a common short verification method. For a finite list of directions and possibly a condition on their colours, the proof provides **blocks** $B$ and **witnesses** $(D,M)$. Here $D$ is a set of omitted rays. The checker verifies that the marks in $M$ are a valid colouring on the complement of $D$, including the requested colour conditions. Such a colouring restricts to any smaller set.

Any subset on which the requested colouring is impossible must contain a block. To verify this, start with the family containing just the empty set. For each block, retain the current sets meeting it. For every current set $S$ disjoint from it, try $S\cup\{b\}$ for each member $b$ of the block. Discard supersets of other sets. Inductively these are the minimal omission sets meeting all blocks seen. Each final omission set must have a witness. This proves the implication because a subset containing no block omits at least one member of every block. **It is unnecessary to trust the producer's assertion that any block is itself an obstruction.** Only small blocks need further attention.

The [C++ checker](tools/omission.cpp) and [Python checker](tools/shells.py) implement this step. A retained set can dominate $S\cup\{b\}$ only if its intersection with the new block is precisely $\{b\}$, with the remaining elements a subset of $S$. This gives the fast update. Two additions from distinct disjoint sets cannot dominate each other because the original family is an antichain.

The [supplement checker](tools/margin.cpp) starts from a verified cover of $H$. It keeps every direction of the chosen supplement $X$ present, using blocks on old rays of size greater than $30-k$. For a surviving omission it checks either an explicit colouring or a direct extension of the original witness by trying the new rays. All perpendicularities are recomputed with integer arithmetic. The [producer](src/margin.cpp) constructs blocks and markings separately.

## Replay

Run from this directory with Python assertions enabled and a C++17 compiler. There is no dependence on the general KS enumeration or a SAT solver. The longest step is the independent enumeration for six positions.

~~~sh
mkdir -p scratch
c++ -O3 -std=c++17 tools/omission.cpp -o scratch/omission
c++ -O3 -std=c++17 -DPINS tools/omission.cpp -o scratch/pinned
c++ -O3 -std=c++17 -DKEX=3 -DHIGHIN tools/outer.cpp -o scratch/outer3all
c++ -O3 -std=c++17 -DKEX=3 tools/outer.cpp -o scratch/outer3
c++ -O3 -std=c++17 -DKEX=4 tools/outer.cpp -o scratch/outer4
c++ -O3 -std=c++17 -DKEX=5 tools/outer.cpp -o scratch/outer5
c++ -O3 -std=c++17 -DKEX=6 tools/outer.cpp -o scratch/outer6
c++ -O3 -std=c++17 tools/margin.cpp -o scratch/margins
python3 -B tools/shellhost.py
python3 -B tools/shells.py
python3 -B tools/outside4.py
python3 -B tools/outercheck.py --forced
python3 -B tools/left6.py
python3 -B tools/bridge.py 3
python3 -B tools/bridge.py 4
python3 -B tools/bridge.py 5
python3 -B tools/bridge.py 6
python3 -B tools/check.py --upper
~~~

The recorded six-ray run separates the generation of the position list from the check of its colourings. The two independent enumerations agree on all 6,423 positions. The command here recomputes both the positions and the exclusions using the checker.
