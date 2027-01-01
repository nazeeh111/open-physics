# Counting possible families of bases

The unit of this enumeration is an **arrangement of bases**, specified by its triples up to a permutation of the rays. Only pairs appearing in a triple are present at this stage. A minimal Kochen–Specker system is among these arrangements with possibly more perpendicular pairs added. [The next stage](COVER.md) deals with those pairs.

Use $n$ for the number of rays and $b$ for the number of triples. Every ray is covered. In the graph joining all pairs within the triples there is no four-cycle. Indeed two distinct real lines through the origin have a unique common perpendicular. Two different bases cannot share two rays. We also require each pair to be used only once. There cannot be any other triangle in the graph, since two triangles sharing an edge would give a four-cycle.

A connected arrangement means that this graph is connected. Equivalently its **intersection graph**, with bases as vertices and an edge for overlap, is connected. The intersection graph determines the arrangement. Its maximal cliques of size at least two give exactly the shared rays. If three bases met pairwise in three different rays, those rays would form a triangle with an edge already used in a basis. Every larger clique therefore also has a single common ray. Give each basis enough private rays, ones used only there, to reach three.

## How the lists were generated

The [generator](src/bases.cpp) starts with a single triple. An extension uses one, two or three old rays, at pairwise distance at least four in the current graph of rays, and enough new rays to make three. A shorter distance would repeat an edge or create a four-cycle. These conditions suffice. A new four-cycle would have either one new edge across an old three-edge path or two consecutive new edges across an old two-edge path. Two disjoint new edges cannot occur in a cycle of length four because the new edges lie in one triple.

Every connected child of at least two bases can be reached this way. Delete a non-cut vertex of the intersection graph, that is, a basis whose deletion leaves it connected. A leaf of any spanning tree works. Delete the rays used only in this basis. The remaining object is an allowed parent.

To avoid duplicates the generator prefers deleting a basis with the fewest shared rays, then the fewest neighbours in the intersection graph, among deletions that leave it connected. Ties use invariant refinements of the neighbours' data. Unresolved ties are compared by exact isomorphism or canonical labelling with the distinguished basis marked. Equal fingerprints never suffice to merge two objects.

For a given parent, flag the bases incident to chosen old rays. Their induced components are disjoint cliques, one for each chosen ray. A connection between two such cliques would give a path of length at most two between chosen rays. A singleton component denotes a private ray, whose alternatives in the same basis are interchangeable. Thus an exact isomorphism of the flagged parent graphs identifies equivalent extensions. If two accepted children are isomorphic, a child isomorphism can be followed by an automorphism taking the chosen deletion to the other chosen deletion. It induces precisely this equivalence on the parents.

Some tests save work before constructing the child.

* An unaltered cheaper removable basis stays removable. With three shared rays its score can increase by at most one, from a new neighbour.
* If the new basis uses only old rays, every removable old basis with a private ray must lose its last private ray. It stays removable because at least one other old basis still connects the new one to the rest. Two private rays of the same basis cannot both be selected. In particular a basis with two private rays stops such an extension.
* A new basis using two old rays must select one private ray from every old basis with two private rays. Each such basis is removable because all its intersections are along its only shared ray. Selecting just its shared ray would leave it cheaper than the new one. The private twins require only one representative.

The version used for the 27-ray split is preserved in [bases_reference.cpp](src/bases_reference.cpp). The 28-ray source has extra early tests. The storage callback in [storebases.cpp](src/storebases.cpp) only writes the visited objects. A binary record in `bN_T.bin` holds $T$ little-endian 16-bit words. For $0\le i<j<k<N$ the word is $i+32j+1024k$.

For the sizes in this study the bit masks are sufficient. If vertex degrees in the triple graph are $d_i$, then $\sum \binom{d_i}{2}\le\binom n2$ by uniqueness of the common neighbour. Since $\sum d_i=6b$, convexity gives $6b/n\le(1+\sqrt{4n-3})/2<6$ at $n\le30$. In particular $b<n$.

## A check independent of the generator's choice of parent

The [mass checker](tools/mass.cpp) has no canonical deletion order. It tests that every stored object is legal, connected and uses all its rays. It tests distinctness by invariants, with exact isomorphism tests for every collision within each size. Isomorphic graphs have equal invariants even if arithmetic wraps in an unsigned fingerprint. The exact test works by trying bijections preserving every edge and checking equal edge counts.

Write $a(H)$ for the number of permutations of the rays preserving an arrangement $H$. The checker counts automorphisms of the intersection graph by successively fixing its vertices and multiplying the sizes of their orbits under the remaining automorphisms. An image counts only if an exact isomorphism witnesses it, or the transposition itself preserves the graph. Every such automorphism lifts to the rays, with an additional factor $p!$ for each basis with $p$ private rays. These are the only free choices because shared rays are determined by the cliques.

For an arrangement $H$ let $A_j(H)$ count unordered choices of $j$ old rays at the required pairwise distances. For $G$ let $D_f(G)$ count connectedness-preserving deletions with $f$ private rays in the deleted basis. Write $\mathcal C_{n,b}$ for the stored connected representatives. For $b\ge2$ and $0\le f\le 2$ the checker compares the two integers

```math
 \sum_{H\in\mathcal C_{n-f,b-1}}\frac{n!}{a(H)f!}\, A_{3-f}(H)
 \quad=\quad
 \sum_{G\in\mathcal C_{n,b}}\frac{n!}{a(G)}\,D_f(G).
```


Both sides count labelled children on $n$ rays with a distinguished deletion. On the left the new labels form an unordered set, giving the factor $1/f!$. On the right we count all legitimate deletions of all labelled copies in the file. If the parents are complete, the right side is a subset count of the left side. With distinctness already checked, one missing connected child would cause strict inequality for at least one value of $f$. Induction starting from the unique single triple therefore proves completeness. Empty buckets also participate. This checks the enumeration without assuming the acceleration rules are implemented correctly.

Through 26 rays [the check](CHECKS.md#check-bound26) verified 73,401,161 connected structures and 1,116 equalities, including empty buckets and the zero incoming counts at one basis. All 71 nonempty buckets through 25 have precisely the same weighted totals as in the [previous run](CHECKS.md#check-mass25). The checker uses unsigned 128-bit integers through $n=26$. Even $26!\binom{26}{3}$ times 62 million is below $2^{128}$. The [reader](tools/bind.hpp) checks the cap, size and SHA-256 of the actual input bytes of each nonempty file. The size and offset multiplications use unsigned size types, with two compile-time tests across the signed 32-bit limit. The complete [inventory](cert/basis26.sha256) has 79 entries and its [digest](CHECKS.md#check-bound26-input) is shared by the mass, private-ray and completion checks.

## Disconnected arrangements and larger counts

Every arrangement is an unordered multiset of connected ones. If $c_{i,j}=|\mathcal C_{i,j}|$ and $F_{n,b}$ counts all arrangements, the generating series is

```math
 \sum F_{n,b}x^n y^b=\prod_{i,j}(1-x^iy^j)^{-c_{i,j}}.
```

[One tally](src/tally.py) expands the factors by binomial coefficients. [The independent tally](tools/counts.py) starts with $F_{0,0}=1$ and uses the logarithmic derivative

```math
 nF_{n,b}=\sum_{i,j}\sum_{k\ge1} i c_{i,j} F_{n-ki,b-kj},
```

with negative subscripts interpreted as zero. It checks split identities, the numbers of subtrees and call counts against the saved histograms, and matches [the full table](CHECKS.md#check-count28). Splits assign subtrees by the visit number modulo the number of parts at a fixed depth. Only part zero counts objects before the split.

| Rays | All arrangements |
|---:|---:|
|21|19,620|
|22|76,192|
|23|347,189|
|24|1,748,733|
|25|9,897,405|
|26|61,790,826|
|27|425,593,323|
|28|3,213,724,883|

For order 27 this independently reproduces the total reported in the [December search](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/robot-research/writeup/lower-bound.md). The split totals at 27 and 28 have no per-object mass verification. Equal totals do not by themselves certify which objects another program visited or what it did about additional pairs.

The raw order-28 total includes **all** admissible arrangements of triples. Of these, 3,213,051,793 have at least 15 bases. The [released run](https://github.com/bwesterb/ks/blob/17c461f790d28530be974c2177b9ee08725ea8e8/robot-research/notebook/24-the-run-of-order-28.md) removes structures containing members of its obstruction library before counting them. Its 654,621,513 is the retained number. [The side-by-side audit](ORDER28.md) explains which rows can be compared.

## Replay

Use a 64-bit little-endian machine and a C++17 compiler with 128-bit integers. On Linux append `-lcrypto` to the mass and coverage compile lines. The checks require assertions. Run from the project directory. If rebuilding the enumeration, use a fresh output directory so that no existing files are overwritten.

~~~sh
mkdir -p scratch
c++ -std=c++17 -O3 src/storebases.cpp -o scratch/store
c++ -std=c++17 -O3 tools/mass.cpp -o scratch/boundmass
if [ ! -d scratch/basis26 ]; then
  mkdir scratch/basis26
  scratch/store 26 scratch/basis26 >scratch/store-rebuilt.txt &&
    cmp results/store26.txt scratch/store-rebuilt.txt
fi
python3 -B tools/index.py 26
scratch/boundmass 26 scratch/basis26 cert/basis26.sha256
python3 -B tools/counts.py 28
~~~

The last command rechecks the saved partition summaries. The two larger runs split at 8 bases into 64 jobs through ray count 27 and at 12 bases into 256 jobs through ray count 28. The [split runner](src/resume.py) and the [independent tally](tools/counts.py) describe the format. A replay of these summaries does not regenerate all 3.7 billion connected representatives.
