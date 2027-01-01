# Seven arbitrary changes still leave a colouring

**Theorem.** Suppose a set of real rays in three dimensions has at most seven rays outside the 49 directions of the integer box $[-2,2]^3$ in some orthonormal frame. If the set has at most 30 members it admits a Kochen–Specker colouring. Thus the minimum in this class is **31**.

For example, keep 23 rays of the [31-ray construction](UPPER.md), discard eight and replace them by any seven lines through the origin. A colouring exists. The seven replacements can have irrational or transcendental coordinates.

The [argument through six replacements](OUTSIDE.md) supplies the notation and the small cases. Assume a counterexample and take an inclusion-minimal one. It must have exactly seven new rays $X$ and at most 23 old rays $C$ drawn from the box $H$. All its rays have degree at least three and occur in orthogonal triples, called bases. In the perpendicularity graph, two distinct vertices have at most one common neighbour. In particular there is no cycle of length four.

Start with **all** of $H$, even its unused rays. Repeatedly position a new ray with two neighbours already placed, by taking their common perpendicular. Write $Y$ for the new rays so positioned, $W=X\setminus Y$ for the others, and $K=C\cup Y$. A ray of $W$ has at most one neighbour in $H\cup Y$. Its degree within $W$ is at least two. Hence the only possible sizes of $W$ are 0, 3, 5, 6 and 7.

## When every position is fixed

If every new ray has two old neighbours in $H$, the [349-direction check](OUTSIDE.md#2-the-case-of-determined-coordinates) applies. Otherwise use the graph and contact enumeration from that section, now on seven vertices. Each new vertex has at least one new neighbour, since the box gives no new ray three neighbours including an orthogonal pair. The graph enumeration includes the number of neighbours in the box, truncated to 2.

Of 3,219 labelled shapes, 2,990 determine all positions by the rule. Positions need satisfy only the tests with the full box. A choice of at most 23 old rays is made later. The [independent enumeration](CHECKS.md#check-outer7wide) gives **55,046** sets of seven positions up to signed coordinate permutations. Its output agrees [byte for byte](CHECKS.md#check-seven-patterns) with the other generation order. Intermediates of cross products are evaluated in signed 128-bit arithmetic. The checker bounds normalized coordinates by $10^{18}$ before reuse, so every sum of three products fits.

For each set of positions, the [covering checker](tools/bridge.py) uses the verified family of colourings on subsets of $H$. The [replay](CHECKS.md#check-bridge7-last) accounts for 3,749,892 blocks, 2,325,503 explicit colourings and 27,203,868 extensions. Each accepted colouring is checked against all perpendicular pairs and triples that it has to cover. This excludes $W=\varnothing$.

## What the old rays can force

A **fixed mark** is a ray marked in every colouring. A **fixed zero** is never marked. An **unavoidable pair** has at least one member marked in every colouring.

The following facts concern **every** choice of at most 23 old rays. They follow from [the small covers](OUTSIDE.md#3-what-a-small-subset-of-the-box-can-force) with the tighter size cutoff, and [two extra checks](tools/left7.py).

1. There is no fixed mark in $C$. There is at most one fixed zero and at most one unavoidable pair. If both occur, the common perpendicular of the pair is the fixed zero. The [first check](CHECKS.md#check-left7a) compares 36 zero records and 12 pair records. If two records can coexist, the union of their required old rays has size at most 23. Every new ray has at most three neighbours in $H$.
2. Every colouring of $C$ extends over a single new ray. Indeed, that ray has no basis or has just the two neighbours in its only basis. The new ray cannot be a fixed mark. Such a mark would need two fixed zero partners among the old rays.
3. Consider two, three or four determined new rays with each new ray in a basis and of degree at least three after adjoining them to $H$. With two new rays there is just one possible pair up to symmetry. No fixed mark occurs on adjoining that pair to $C$. The [old-mark check](CHECKS.md#check-outer-force7) finds only obstructions requiring at least 25 old rays, and the [new-mark check](CHECKS.md#check-left6-fresh) finds none. With three or four determined new rays there is at most one fixed mark. The [three-ray check](CHECKS.md#check-left6-fresh) treats 12 families. The [four-ray check](CHECKS.md#check-left7b) treats 75 families, 197,486 blocks and 608,098 lists. In the latter test all four new rays must be present.

### Two additions cannot force a mark, even before testing their degrees

Suppose there are two new rays $x,y$ in $K$, both determined by the rule. If each has degree at least three and belongs to a basis in $K$, item 3 applies. Otherwise delete one failing a test, say $x$. Every colouring of the remainder extends, and item 2 rules out fixed marks among the remaining vertices.

If $x$ were a fixed mark it would have to be in a basis. Its only neighbours would be the other two members, always unmarked in $C\cup\{y\}$. They cannot both be old, by items 1 and 2. Thus they are $y$ and the fixed old zero $z$. In every colouring of $C$ some old neighbour of $y$ other than $z$ must be marked, since otherwise we could mark $y$. There are at most two such neighbours, and no fixed old mark. They must form the unavoidable pair. Its perpendicular would be both $y$ and $z$, which are distinct. This contradiction proves the claim.

## Five, six or seven unplaced rays

Each ray of $W$ has at most one contact in $K$. Record which rays have contacts and which contacts coincide. There are few possible patterns. The [boundary checker](tools/floating.py) builds all graphs of minimum degree two without four-cycles in increasing order of degree. For each, it partitions the vertices with contacts into blocks, one for each distinct contact. A vertex of degree two must have a contact. Two vertices with a common neighbour cannot use the same contact. A vertex must belong to a basis, which here means a triangle within $W$ or an edge of $W$ with a common contact.

For a fixed pattern, try every subset of contact labels as the marked labels and test whether a choice of further marks in $W$ works. There is no need to test edges among the contacts. Those constraints are already satisfied by any colouring of $K$, and no ray in $W$ can be in a basis with two contacts. Allowing all subsets is therefore safe. A **failure** is a subset which does not extend. The [counts](CHECKS.md#check-floating-check) agree with a [separate enumeration](src/floating.py).

| Size of $W$ | Graphs | All subsets extend | One label in every failure | Two pairs required |
|---:|---:|---:|---:|---:|
| 5 | 2 | 1 | 1 | 0 |
| 6 | 4 | 4 | 68 | 3 |
| 7 | 10 | 20 | 111 | 13 |

The last three columns count patterns, including placements of their contacts. In the last column there are at least two different pairs of labels each meeting every failure. At size six this is checked even after excluding any one specified label from the pairs. Thus both pairs can be chosen entirely old, since only one new vertex is in $K$. At size seven all contacts are old.

A counterexample requires every colouring of $K$ to fail. The last column contradicts item 1. A common label in every failure would be a fixed mark in $K$. This is excluded for zero, one or two new rays by the preceding arguments. Since $K$ is colourable, the first column of patterns is impossible too.

## Three unplaced rays

The three rays form a triangle. Each has one contact in $K$, and the three contacts are distinct by uniqueness of the common perpendicular. If a contact were unmarked, we could mark its neighbour in the triangle. Thus **three distinct fixed marks** are needed in $K$.

Here $Y$ has four rays. Repeatedly remove a member of $Y$ with degree below three or no basis in the current set. Every colouring after removal extends across it. Any fixed mark that survives removal stays fixed.

* If all four survive, item 3 applies. If two survive, each needs two neighbours in $H$, and the pair case of item 3 rules out even one surviving fixed mark. A lone survivor is impossible.
* If three survive, at least two fixed marks survive. A determined triple contradicts item 3. If the triple is no longer determined after deletion, all three must be undetermined, since one or two undetermined rays cannot each have degree two among themselves. They form a triangle with three distinct old contacts. None of these three new rays is fixed, since another can be marked by leaving its contact unmarked. For an old ray $u$ one can leave $u$ and some contact unmarked together. Use $u$ itself if it is a contact, and otherwise at most one of the three pairs is unavoidable. Hence no old mark is fixed either.
* If none survive, all colourings of $C$ extend. No old ray is a fixed mark. The three fixed new marks are pairwise nonperpendicular. Each must occur in a basis of $K$, since a mark on a ray in no basis could be erased. Its two partners must be permanently unmarked. Only the fourth new ray and at most one old zero are available for this. The same two partners cannot have three distinct common perpendiculars.

This exhausts the possibilities. The upper bound in the theorem follows from the 31-ray set in the box.

## Reproduction

Run the [checks through six](OUTSIDE.md) first. Then run the following with a C++17 compiler supporting signed 128-bit intermediates and Python 3.10 or later with assertions enabled. The enumeration of seven positions is the expensive step.

~~~sh
c++ -O3 -std=c++17 -DKEX=7 tools/outer.cpp -o scratch/outer7
c++ -O3 -std=c++17 -DKEX=4 -DHIGHIN tools/outer.cpp -o scratch/outer4all
c++ -O3 -std=c++17 -DGROUPS tools/omission.cpp -o scratch/groups
python3 -B tools/left7.py
python3 -B tools/floating.py
python3 -B tools/bridge.py 7
~~~
