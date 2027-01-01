# What the order-28 data prove

The [December 29 release](https://github.com/bwesterb/ks/blob/9cad3ba7dc48b6aec63e068b31a2dbe49c45b851/robot-research/notebook/24-the-run-of-order-28.md) reports a provisional lower bound of 29. I independently excluded all **153,991 saved graphs**, twice. The remaining concern is coverage. A proof about those graphs cannot rule out an omission before they were saved.

## 1. Identifying the data

The [compressed file](https://github.com/bwesterb/ks/blob/17c461f790d28530be974c2177b9ee08725ea8e8/robot-research/data/order28/candidates.g6.gz) has SHA-256 digest

~~~text
a007f23b6886f70efe8db13c5dbf10ea3e86e34f19be4f9341028f131e9edef3
~~~

The decompressed graph6 file has digest

~~~text
06de20bd8a5551fd5c784ae271e9b1f2ecdeb7c4a62b8c1abe811dcee6586edc
~~~

The checker compares both local copies byte for byte after decompression. A [separate traversal](src/can28.cpp) checked that each row is a square-free uncolourable graph on 28 vertices, all covered by triples, of minimum degree at least three. The [counts](CHECKS.md#check-can28) are numbers of records. No assumption of distinct isomorphism classes is needed.

| Bases | Records | With one isolated basis |
|---:|---:|---:|
|14|3|0|
|15|23|6|
|16|16|7|
|17|66,565|54,838|
|18|86,654|265|
|19|730|0|
|**Total**|**153,991**|**55,116**|

An isolated basis has no ray in common with any other basis. It can still have perpendicular pairs joining it to other bases.

## 2. Two exact exclusions

Use the following identity for four distinct unit representatives on a three-edge path $p,q,r,s$:

```math
 p\cdot s=\det(p,q,r)\det(q,r,s).
```

The factors are nonzero, since a zero determinant would make the two endpoints of a two-edge path proportional. This identity gives two ways of doing arithmetic with the same graph.

* For the [first pass](CHECKS.md#check-order28) I used signs. On 152,200 graphs the listed paths make every unknown sign cancel but leave an odd number of determinant reversals. The other 1,791 graphs have 1,723 product proofs and 68 sign deductions. In the [compressed path proof](cert/order28/path.gz) each row starts with an unsigned 16-bit count. Each following unsigned 32-bit integer packs four five-bit vertex numbers, first vertex most significant. All words are little-endian. A zero count selects the next proof in the [residual file](cert/order28/residual.jsonl.xz).
* For the [second pass](CHECKS.md#check-all28b) I used the [product search](src/product.cpp) on every row. On 153,895 graphs, raising path identities to integer powers forces a product of numbers at most one, with a strictly smaller factor, to equal one. The remaining 96 have explicit sign deductions. The second proof file has one line per input. The [reproduction program](reproduce.py) builds it locally to keep the checkout smaller.

The [checker](tools/order28.py) reconstructs every used path and the relevant arithmetic. The [geometric explanation](GEOMETRY.md) details strictness and the sign deductions. These are two certificate sets with some common checker routines and a common path identity. Each saved graph is impossible even if the real rays have further perpendicularities.

~~~sh
python3 -B tools/order28.py
python3 -B reproduce.py audit_products
~~~

## 3. Reconstructing the count before the search for additional pairs

The [independent unfiltered count](CENSUS.md) is 3,213,724,883. The reported 654,621,513 counts structures **after** a preliminary filter. In the [options](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/robot-research/experiments/order28-run/conf.sh), `-QT` replaces the list selected by `-Q 20` with 60 tuned patterns in [the solver](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/robot-research/experiments/order28-run/solver/kbH.cpp).

The complete 7,257-graph solver library is [missing from the release](https://github.com/bwesterb/ks/blob/17c461f790d28530be974c2177b9ee08725ea8e8/robot-research/experiments/order28-run/README.md). I recovered the 60 preliminary patterns from a [separate catalogue](src/collect.py). The [checks](tools/plan60.py) match all 60 ordered identifiers and all 434 vertex traversals to the saved search plan. A traversal identifier is a 32-bit fingerprint. Agreement on those values alone would be insufficient to establish byte identity. All 60 recovered graphs have direct [geometric exclusions](CHECKS.md#check-plan60), with no reliance on a fingerprint for soundness.

The [explicit matcher](src/guards.hpp) and [compiled matcher](src/compiled.hpp) agree through order 25. Each checks injections of the forbidden edges. A pattern has minimum degree at least three, so it must lie in the part left by repeatedly deleting vertices of degree below three. This is the 3-core of the graph of within-basis pairs. It is unnecessary to inspect any other vertices. While adding a new basis a first occurrence must use an edge of that basis.

The historical control numbers can be accounted for exactly. [The 20-pattern control](CHECKS.md#check-filtered-small) reproduces 4,014,401 at 25 rays and 21,092,893 at 26. The 60-pattern test instead gives 3,733,419 at 25. This explains the otherwise apparent disagreement with the order-25 comparison. It does not by itself identify every setting of the earlier run.

### A shortcut for the first five rows at 28

For a connected graph $P$ with $m$ edges, $v$ vertices and $h$ edge-disjoint triangles, put $d(P)=m-v+1-h$. This is the dimension of its cycle space over the two-element field after quotienting by the triangle boundaries. In a square-free host, distinct triangle boundaries have disjoint supports. A sum of host triangle boundaries lying entirely in an embedded subgraph must be a sum of triangles already there. Consequently $d$ cannot decrease under embedding into a connected square-free graph.

For a connected arrangement of $T$ bases on $n$ rays this gives $d=2T-n+1$. All 60 patterns are connected and have $d\ge3$. Thus no connected order-28 structure with at most 14 bases is removed. A disconnected order-28 structure has components of size at most 25. Since the patterns are connected, we can simply form multisets from the separately filtered component counts through 25. The [arithmetic check](tools/filtered.py) recovers these five rows.

### The full count

I also applied the compiled filter throughout the generation through 28 and recombined the connected components. The [full comparison](CHECKS.md#check-filtered-full) agrees with all ten reported counts. The last row before the total groups every arrangement with at least 19 bases. The unfiltered column comes from a [separate enumeration](CHECKS.md#check-count28).

| Bases | Unfiltered | Retained | Removed |
|---:|---:|---:|---:|
|10|3|3|0|
|11|46|46|0|
|12|1,007|1,007|0|
|13|27,473|27,468|5|
|14|644,561|643,198|1,363|
|15|10,473,967|10,217,723|256,244|
|16|103,416,255|88,006,493|15,409,762|
|17|533,977,666|291,556,837|242,420,829|
|18|1,238,562,334|235,674,880|1,002,887,454|
|19 or more|1,326,621,571|28,493,858|1,298,127,713|
|**Total**|**3,213,724,883**|**654,621,513**|**2,559,103,370**|

~~~sh
python3 -B reproduce.py full_counts
~~~

These checks address the placement of bases and the impossibility of the displayed final graphs. They do not certify every branch adding further edges. The release explicitly reports no search certificates. In particular the full pruning library, the omitted gate inputs and the correctness of each internal case split remain separate issues. For the lower bound [proved here](LOWER.md) I used an independent inventory and completion proof without that library.
