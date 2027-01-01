# A forbidden mark needs eight other bases

**Theorem.** Let $P$ be any ray in a finite set of distinct real rays in three dimensions. If at most seven of its orthogonal triples avoid $P$, a Kochen–Specker colouring exists in which $P$ is marked.

Thus a KS set with $T$ bases and a ray belonging to $k$ of them satisfies $T\ge k+8$. A second application concerns a set in which every colouring marks a given ray. Each of its perpendicular neighbours needs at least eight bases away from that neighbour.

## Why there are just twenty cases

Suppose otherwise. Choose a smallest set among all counterexamples to the theorem, allowing the choice of $P$ to vary. Let $b\le7$ be the number of bases avoiding $P$. Every ray except $P$ must belong to one of these bases, since otherwise it could be restored unmarked after deletion. There are at most $1+3b\le22$ rays.

[The 19-ray theorem](NEVER.md) excludes sets through 19. [The equality classification](TWENTY.md) excludes 20 because its one example has 11 bases avoiding the forbidden mark. We have $b=7$ and either 21 or 22 rays. For 21 there is exactly one repeated incidence among the other 20 rays. Two triples meet in a single ray and five are disjoint from everything else. For 22 all seven triples are disjoint.

Call a neighbour of $P$ **blocked**. Two distinct rays have a unique common perpendicular. Thus a triple away from $P$ can have at most one blocked ray. The two triples sharing a ray can have **at most one between them**. Indeed, two blocked private members would have both $P$ and the shared ray as common perpendiculars.

There are at least two blocked rays. With none, colour the other rays and mark $P$. Such a colouring exists because the smaller nonempty set has only the seven bases and we can prescribe any first mark by minimality. With just one blocked ray, prescribe one of its two partners in a basis away from $P$. Again we could mark $P$.

Keep all within-basis edges in the seven triples and all edges at $P$. Among extra edges away from $P$ keep just those joining unblocked rays. This preserves the obstruction. Bases at $P$ are hit automatically upon marking it, and no edge between two blocked rays is required. There is no triangle at $P$ in the reduced graph. No new edges may be inserted there after the blocked rays have been specified.

Every vertex other than $P$ needs degree three in the reduced graph. A blocked vertex already has three neighbours. A vertex in two listed bases has at least four. For an unblocked vertex $w$ with just two basis partners, delete $w$, mark $P$ in the smaller set and restore $w$ marked just when both its partners were unmarked. Any edges discarded at $w$ had a blocked endpoint. The smaller instance still has at most seven bases avoiding $P$.

Label $P$ by zero. For 21 rays let the meeting pair of triples be $123,145$, where $123$ denotes the set of three indices. Its blocked member, if any, may be chosen as 1 or 2 by symmetry. Put the isolated triples next, in consecutive groups of three. Place those with a blocked member first and put that member first within each group.

| Rays | Blocked in the meeting pair | Number of isolated triples with a blocked ray | Cases |
|---:|---|---:|---:|
|21|none|2–5|4|
|21|shared ray|1–5|5|
|21|a private ray|1–5|5|
|22|no meeting pair|2–7|6|

Within one basis permute its unblocked private members. Isolated triples of the same type may be exchanged as groups. As in the [lexicographic proof](COVER.md#keeping-a-representative-of-every-symmetry-class), compare the first **unblocked** member of each group. Extra neighbours are ordered by their earliest index. A blocked member has no extra choice and all blocked positions have the same prescribed role under these permutations.

## Verification

The [search](src/seedprofile.cpp) and [reader](tools/seedmain.hpp) generate the twenty cases separately. The reader uses the [fixed-mark trace rules](NEVER.md#3-what-was-checked). It carries already proved edge exclusions into descendants. Each marking used to generate a branch includes $P$. Each emitted graph still requires a proof that it cannot be embedded.

The [replay](CHECKS.md#check-seven) used 22,575,127 instructions including 1,151,707 determinant sign failures and 6,605,309 angle failures. It emitted 114,441 rows. Applying [the squared-cosine test](TWENTY.md#3-the-interval-test-in-the-second-row) without subdivision excluded 111,609 of these. Just three of the twenty cases needed further work.

| Case | Rays | Blocked in meeting pair | Isolated triples with a block | Graphs requiring a split | Closed interval leaves |
|---:|---:|---|---:|---:|---:|
|6|21|shared|2|3|9|
|16|22|no meeting pair|3|2,311|10,100|
|17|22|no meeting pair|4|518|1,620|

The [second reader](tools/finish7.py) insists that the [split records](cert/seed7/) cover exactly those rows. The splits cover both closed sides of each threshold. The reader computes the endpoint inequalities afresh. The [search for splits](src/pathsplit.cpp) uses a coarser integer grid and a different order of propagation. Only the reader's successful exclusions matter to the proof.

Start with the [equality check](TWENTY.md#4-replay). For these additional traces use the following commands. On Linux append `-lcrypto` to the first compile line. As throughout, keep assertions enabled.

~~~sh
mkdir -p scratch results/checked
c++ -O3 -std=c++17 -DSEVEN tools/zero.cpp -lz -o scratch/sevenread
for n in 21 22
do
  c++ -O3 -std=c++17 -DDIM=$n tools/seveninterval.cpp -o scratch/interval$n
  c++ -O3 -std=c++17 -DDIM=$n tools/cosines.cpp -o scratch/cosines$n
done
python3 -B tools/finish7.py
~~~

The [full replay](CHECKS.md#check-fullseven) includes the trace reader, the unbranched interval test and every remaining proof. The cost is independent of the size of any larger set to which the theorem is applied.
