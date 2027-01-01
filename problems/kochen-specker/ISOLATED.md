# Twelve bases on 26 rays can have at most two isolated bases in a counterexample

**Computer-assisted theorem.** A set of 26 distinct rays in $\mathbb R^3$ with exactly twelve orthogonal triples is colourable if at least three of those triples share no ray with any of the other triples. Each such triple is called an **isolated basis**. Perpendicular pairs between different isolated bases, or from them to other rays, are allowed.

For instance, three separate coordinate frames with generic rotations contribute three isolated bases. The difficulty is that even one extra perpendicular pair can rule out a tentative choice of marks. The calculation takes all such pairs into account.

## Counting the arrangements

A counterexample at 26 would be of minimum cardinality by the [exclusion through 25](LOWER.md). Every ray would therefore belong to a basis, and the graph would have minimum degree three.

A root records all the bases, up to renaming the rays, before additional perpendicular pairs are chosen. Removing $j$ isolated bases is a bijection between roots with at least $j$ such bases and the unrestricted roots on $26-3j$ rays with $12-j$ bases. The inverse appends $j$ disjoint triples. The [component count](CENSUS.md) gives the following numbers.

|At least this many isolated bases|0|1|2|3|4|5|
|---|---:|---:|---:|---:|---:|---:|
|Roots|7,962|5,010|1,380|120|1|0|

The roots are candidates. They need not admit real coordinates.

## Two passes through the possible edges

The first pass tries every root with a limit of 35,000 visits per root. A root hitting the limit loses its whole partial proof. It contributes a single deferral word instead. The [reader](tools/reserve.cpp) reconstructs all 7,962 roots from the checked component inventory. It verifies every completed branch and writes out each deferred list of twelve triples. Its output has to agree byte for byte with the generator's output.

There are 1,482 deferred roots. To detect an isolated basis, first collect the labels that occur at least twice anywhere in the list. A triple is isolated precisely when it avoids these labels. This test selects **78** deferred roots. The other 42 of the 120 were already checked in the first pass. There is also a check using the order of enumeration. The isolated triple is the smallest component, and the lists are ordered lexicographically by components. Exactly the first 120 lists start with at least three isolated triples. The two selections must agree.

For each selected root the second pass starts from scratch, using its index in the full enumeration. The reader checks that it selected just one root. Any further deferral, missing tree or unsupported geometric output fails the proof.

Both passes use the [edge splits, ordering rules and determinant signs](COVER.md) and the [restriction on shared neighbours](CUBES.md#necessary-clauses). They reserve the still necessary contacts of a basis as in [the eleven-basis argument](BUDGET26.md#reserving-room-for-future-contacts). They use no angular prices. At most seven of the twelve bases can meet the perpendicular plane of a ray, by [the plane bound](EQUATOR.md). The second pass reduces seven to six for a private ray by [the private-ray theorem](AZIMUTH.md).

For the additional proof words, `0xfffffffb` denotes a failed reservation or capacity test. Hints 4 and 8 both require a proved need for another neighbour. They name a vertex with no extra incident edge so far. The same disjunction over its possible neighbours is valid in both cases.

|Part|Roots read|Proof words|Determinant contradictions|Further geometry|
|---|---:|---:|---:|---:|
|First pass|7,962|4,664,853|864,892|0|
|Selected continuations|78|419,099,710|73,891,650|0|

The [coordinator](tools/isolation.py) checks a [manifest](cert/isolation.json) containing the word count and SHA-256 digest of each **uncompressed** tree. It also matches the exact index set. The [summary](CHECKS.md#check-isolation) checks records from the individual replays. For a new run, follow the [prerequisites](RUN.md#further-order-26-exclusions) and run `python3 -B reproduce.py isolated`. This regenerates missing trees and runs the readers again.

**Scope.** This proof leaves 1,404 deferred roots with at most two isolated bases. They are outside this calculation. Their presence does not show that any of them can occur in a Kochen–Specker set.
