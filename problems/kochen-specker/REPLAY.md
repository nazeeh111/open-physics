# Auditing other searches

A lower bound has two distinct obligations. First the search must cover every possible smaller system. Then each rejected case needs a reason that holds for real lines in three dimensions. A complete list of exclusions can settle the second obligation for the listed cases and still leave the first open.

## The archive for complex dimension three

The geometric part of [this archive](https://github.com/ZchengH20/Kochen-Specker-Complex-3D-Lower-Bound-27/tree/2c9d2e1445485e5bcff976948edfe9ba96d48422) also applies to real lines. Embed real unit representatives in complex space. Their Hermitian dot products are unchanged.

I wrote a [new verifier](tools/ledger.py) that reads the selected original ZIP files without extracting or running their programs. It checks the file manifest, traverses every saved order-24 and 25 checkpoint in the resumed runs, and includes their earlier graph file. For order 26 it matches each entry of the job list to its checkpoint and checks every output against the final graph list. The 504 inputs with outputs occur in 869 job files, because a single input can have many parts.

| Order | Records checked | Different labelled graphs | Phase | Length | Rank |
|---:|---:|---:|---:|---:|---:|
|24|2|2|2|0|0|
|25|978|970|975|3|0|
|26|25,114|25,114|24,991|114|9|

The last three columns count records including repetitions. The 26-ray ledger uses the 35 local records for row 7530 and the completed server file with 142 records for row 7823. Those two special rows use zero-based numbering. The 29,367 jobs cover ranges totalling 50,603,428 inputs with no missing part of a listed range. This is the set *after* the prescreen. Our separate [unpruned count](CENSUS.md) for that order is 61,790,826.

**Phase.** On a non-backtracking walk $a-i-j-b$ the endpoints may coincide. With unit vectors and the Hermitian product conjugate-linear in the first argument,

```math
 \langle a,b\rangle=\overline{\det(a,i,j)}\,\det(i,j,b)\ne0.
```

Complete $i,j$ to a unitary basis. In these coordinates the endpoints have only their third component in common, and both third components are nonzero. The two determinants acquire a common phase under a change of unitary basis, which cancels.

Thus the phase of the first determinant minus the phase of the second plus that of the inner product is zero modulo $2\pi$. Sorting determinant arguments contributes one $\pi$ per transposition. Reversing a scalar product reverses its phase. For each certificate the verifier sums the equations with integer weights. Every unknown cancels and the remaining number of half-turns is odd, a contradiction.

**Length.** Use the absolute squares in [the three-edge identity](GEOMETRY.md). These proofs cancel all the cosines, leaving same-sign powers of positive sines. The verifier checks for a separate simple path proving strictness for every remaining factor.

**Rank.** Each basis has three rank-one projectors summing to the identity. The verifier reconstructs the required triangles from incidence masks and checks every pair against the original adjacency. For each of nine records a sum of nine basis equations minus eight others gives $2P_x+2P_y=I+P_z$. The left side has image of dimension at most two. The right is invertible.

The [replay log](CHECKS.md#check-ledger) records checks on saved outputs and job accounting. The prescreened inputs themselves, billions of internal decisions, and complete symmetry and enumeration coverage were not replayed. As the [report](https://github.com/ZchengH20/Kochen-Specker-Complex-3D-Lower-Bound-27/blob/2c9d2e1445485e5bcff976948edfe9ba96d48422/docs/REPORT.md) explains, the archive is not a trace covering every internal prune. The independent check here does not convert its conditional bound of 27 into an unconditional one.

## Symmetric graphs and a supplementary six

For the [public December files](https://github.com/bwesterb/ks/tree/94fe44e2ff626cc9d9aad1231629376b4892a0a3/robot-research/data) I independently generated proofs on all rows of four more files. These are snapshots, so different rows or files can refer to the same graph.

| File | Rows | Product | Sign |
|---|---:|---:|---:|
|`order26/candidates-sparse-part.g6`|6|6|0|
|`symmetric/u.28.2.g6`|4,193|4,185|8|
|`symmetric/big30.g6`|2,798|2,798|0|
|`symmetric/open_all.g6`|64|63|1|
|Total|7,061|7,052|9|

The six at order 26 came from an abandoned part of a search. The symmetric files contain 4,204 entries on 28 rays and 2,851 on 30. A fresh [integer elimination program](src/product.cpp) supplies path products. Whenever it hits its coefficient limit it tries another pivot order. An unresolved record goes on to a separate sign test. The [checker](tools/supp_check.py) verifies the input hashes and all [proof records](cert/sym.jsonl.xz) in order, using Python integers. See the [replay log](CHECKS.md#check-symcheck). The [symmetry study](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/robot-research/writeup/symmetric.md) itself left half-turns open at 30.

~~~sh
python3 -B tools/ledger.py
python3 -B tools/supp_check.py
~~~
