# Eleven bases do not suffice on 26 rays

**Theorem.** A smallest real three-dimensional Kochen–Specker set on 26 rays cannot have exactly eleven bases. The result also excludes any uncolourable 26-ray set with that many bases, by the [lower bound of 26](LOWER.md).

The [eleven-basis inequalities](ELEVEN.md) leave 21 possible arrangements of the triples. The rest of this proof rules out all ways of completing them with additional perpendicular pairs. The search is finite and uses no external candidate list.

## Where the 21 roots come from

Every surviving arrangement has seven rays occurring twice. The others occur once. Take the graph on the seven shared rays, placing an edge just when the two rays occur in the same basis. The graph recovers all the bases up to a renaming of private rays. Triangles are shared triples, the remaining edges each use one private ray, any missing incidence at a shared ray uses two private rays, and the remaining bases are disjoint triples of private rays.

The [input file](cert/eleven26.json) gives a label, eleven triples encoded by their bit masks and a row of prices for each arrangement. The label has no mathematical role. The [reader](tools/budget26.py) regenerates the 223 possible arrangements after the multiplicity bound, applies the five price rows, and checks each of the 21 surviving graph signatures exactly once. The separate [labelled enumeration](tools/elevencheck.py) checks the initial restrictions. A full-set check requires every root.

## Reserving room for future contacts

We use the edge choices, geometric sign constraints, colouring branches and ordering conventions of the [completion proof](COVER.md). Fix one basis $F$ and let $U$ be the number of bases disjoint from it with no contact yet. For $i$ in $F$, count the distinct neighbours of $i$ lying in some basis disjoint from $F$, and let $d_i$ be the shortfall of that count below two, or zero if there is no shortfall. We already know

```math
                 U\ge\min(4,\ \sum_{i\in F} d_i).
```


A private ray still lacking an extra edge must acquire one. The same is true of a shared ray with at most one shared basis partner, by the [required-neighbour lemma](CUBES.md#necessary-clauses). Let $R\subseteq F$ be the rays with such an unmet requirement. Before trying any edge we can insist that

```math
           U-|R|\ \ge\
           \min\left(4,\ \sum_{i\in F}\max(0,d_i-{\bf1}_{i\in R})\right).
```


Indeed take one promised edge at each member of $R$ in any successful completion. Each costs at least one previously untouched basis. Different contacts use different bases since two disjoint bases admit at most one contact. Each reduces its own shortfall by at most one. The original inequality applies to this intermediate graph too, proving the test.

A proposed extra edge from $i$ to a ray belonging to $k$ bases costs **all $k$**. To test that proposal substitute $R\cup\{i\}$ for $R$ and subtract a further $k-1$ on the left. We can apply this at every basis of $i$. We also check the five-basis plane bound and the four untouched bases for each extra pair. All these tests use necessary conditions in every extending graph.

## Revising the angular bound at each step

Use $b_i$ as in [Section 2 of the angular argument](ELEVEN.md#2-the-available-neighbours). It counts touched bases beyond the bases through $i$. Here $b_i\le4$ for every ray, including the [sharper result for private rays](AZIMUTH.md). Across an extra edge $ij$ we have $b_i+b_j\le7$.

At a vertex take $r_1,r_2$ to be the eventual numbers of extra neighbours occurring once and twice, respectively. Each count lies between the number already present and the number still possible including those present. If an existing extra neighbour has already reached four, impose $b_i\le3$. Retain the local incidence and mandatory-neighbour restrictions from the eleven-basis inequalities.

For each vertex maximize the [adjusted angular allowance](ELEVEN.md#4-checking-five-short-inequalities) over this small rectangle of counts. The extra prices in each input row are valid by the same cancellation along an edge as before. In particular they need only have the indicated signs. The maximum is an upper bound even though some pairs of local choices would be incompatible.

If the sum of these maxima is below a billion, the branch is impossible. Otherwise hold the other 25 maxima fixed. If using no extra edge at a particular vertex leaves too little, demand an edge there. If increasing one count by one leaves too little even with all later increases permitted, remove those candidate edges. The tests that use these new restrictions take place after the reservations above.

## Independent replay

The [producer](src/complete.cpp) updates counts and [caches the rectangle maxima](src/costs.hpp). The [verifier](tools/budgetread.cpp) reconstructs the touched bases as sets and computes each maximum afresh. It shares only the ordinary verifier's binary reader, bit operations and determinant sign calculation. It has no dependency on the search algorithm.

In addition to the ordinary proof words, `0xfffffffb` asserts failure of the reservation test, `0xfffffffa` asserts failure of the angular test, and `0x80000000 + i` uses the extra-edge requirement at vertex $i$. For these trees the verifier accepts modes 4 and 8 as synonyms. Both require an independently justified need for an extra edge. The writer uses 4 for a private vertex and 8 for a shared one. The reader must justify every word and consume the whole tree. No unfinished root or unexplained geometric output is accepted.

The [full replay](CHECKS.md#check-budget-all) checked **63,932,488 words**. Of these 13,508,171 certify angular failure and 7,101,291 certify inconsistent determinant signs. The other 43,323,026 specify disjunctions, including those with no alternatives left. No additional geometric case remained. A [second generation](CHECKS.md#check-budget-rebuilt) reproduced all 21 uncompressed streams exactly under byte comparison. The [expected lengths and SHA-256 digests](cert/budget26.json) are checked against uncompressed trees at replay. This identifies the calculation independently of gzip compression choices.

Run `python3 -B reproduce.py profiles budget26`. The first stage independently checks the angular allowances. The second generates missing trees and verifies every root. The five-basis plane and private-ray results are separate prerequisites in the [reproduction guide](RUN.md).
