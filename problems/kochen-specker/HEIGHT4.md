# The height-four cube has just six minimum sets

**Computer-assisted theorem.** Take the lines spanned by all nonzero integer triples between $-4$ and $4$ in each coordinate. Among their subsets of size at most 31, exactly six have no Kochen–Specker marking. They are the six distinct signed coordinate permutations of the [Conway–Kochen set](UPPER.md).

This gives an exact minimum inside the cube. The [change of coordinates argument](TILTED.md) extends the classification to **every invertible linear image of the cube**. There is no height restriction in the original minimum problem, so neither theorem settles it.

## Which directions have to be tested?

Divide by the greatest common divisor and choose the sign that makes the first nonzero entry positive. This leaves 289 directions, ordered lexicographically. Join two by an edge if their integer dot product is zero. Each triangle is a basis.

Suppose a subset has no marking and take a smallest such subset inside it. Every ray lies in a basis. Otherwise we could restore that ray unmarked after colouring the rest. Every ray has at least three neighbours. If its only neighbours were its two partners, we could mark the ray exactly when both partners were unmarked. Thus we may repeatedly delete any ray that fails either test in the current graph. Every smallest counterexample survives all rounds.

The result, called the **core** here, has 205 rays, 762 perpendicular pairs and 110 bases. The [Python check](tools/height_four.py) deletes a whole round at once. The [C++ check](tools/height4read.cpp) uses cross products to find bases and removes one ray at a time.

## One marking rules out many subsets

Start with any independent set of rays in the core. Think of them as the rays already marked. Keep a list of the bases it misses. A subset that contains no entire basis on this list inherits a legal marking, by restriction. Thus **every uncolourable subset must contain an entire missed basis on every list**.

For example, if one marking misses only $A$ and $B$, we may reject a candidate that omits one member of $A$ and one of $B$. The omitted members could even be the same ray. The test requires the whole of $A$ or the whole of $B$ to be present.

The [144 independent sets](cert/height4/cover.hex) are hexadecimal bit masks. The least significant bit denotes the first surviving ray. Each mask and every image under a signed coordinate permutation is checked for independence. Simultaneous reversal acts trivially, leaving 24 transformations. They give 3,411 distinct lists of missed bases, including 2,016 lists of length seven. We need no optimality property of these lists.

## The finite contradiction

Use a Boolean variable for membership of each ray. A basis variable is true exactly when its three rays are present. Each selected ray must lie in a selected basis. To enforce degree at least three, exclude any choice in which all its chosen neighbours are confined to a prescribed pair. Do this for every pair of its neighbours. The formula includes two redundant families of clauses to match the proof files. An auxiliary edge variable implies both endpoints, and a ray in only one host basis needs a neighbour outside that basis.

To enforce a maximum of 31, an auxiliary variable $c_{ij}$ is forced true when the first $i$ rays contain at least $j$ choices. Selection of the current ray forces level one and advances each previous level by one. Previous levels also carry forward. Once level 31 is reached the next ray cannot be selected. Conversely the actual prefix counts satisfy all these clauses for any choice of at most 31 rays.

Require a whole missed basis from each list. For each of the six known images, require at least one of its 31 rays to be absent. This last step is safe for both conclusions. A smaller solution would automatically omit a ray from every image. A different solution of size 31 would also have to do so.

It remains to split on one orbit. If any ray with absolute coordinates $1,2,3$ in some order occurs, a symmetry takes it to $(1,2,3)$. The six known images are closed under this symmetry. The missed-basis conditions are valid afresh after any relabelling. In the other case exclude the entire orbit of 24 rays.

| Case | Variables | Clauses | Verified inferences |
|---|---:|---:|---:|
| [Select $(1,2,3)$](cert/height4/uniq-pin.rup.xz) | 6,967 | 23,840 | 89,882 |
| [Exclude its orbit](cert/height4/uniq-none.rup.xz) | 6,967 | 23,863 | 38,189 |

Both formulas imply a contradiction. Every uncolourable set of at most 31 rays must therefore contain a known image, hence equal it. The [upper-bound check](tools/check.py) verifies uncolourability and supplies a colouring after every single deletion. Signed coordinate permutations preserve every perpendicularity.

## What a checked inference means

Each compressed stream contains lines of the form `id literals 0 hints 0`. A literal is a variable or its negation. To check a new clause, temporarily make all its literals false. Read the earlier clauses named by the hints. Each must force its sole remaining possible literal or give a direct contradiction. A contradiction proves the new clause by reverse unit propagation, abbreviated RUP. Add it and continue. The final derived clause has no literals, proving impossibility without a trusted SAT solver.

Both readers generate their own graphs and formulas. The [Python reader](tools/check_five.py) uses sets of literals and the [C++ reader](tools/boxproof.hpp) uses an indexed truth table. The later grid checks use this same inference rule.

~~~sh
python3 -B reproduce.py height4
~~~
