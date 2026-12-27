# From the three disk archives to one Lean table

[Why the disk test works](DiskChecks.md) · [Integer replay](DiskArchive.md) · [Input reader](certificates/direction_table.py) · [Lean counts](certificates/direction-table-axioms.txt)

For each rectangle we need a bound on a whole disk of conditional qubit means. The order of the two measurements matters. A tail rectangle needs just the reverse order. Every other rectangle needs both orders.

## Why there are 3,226 directions

| Type of rectangle | Rectangles | Directions | Subdivision cells | Directions using finer bounds |
|---|---:|---:|---:|---:|
| Bounded | 992 | 1,984 | 470,309 | 340 |
| Tail | 280 | 280 | 18,337 | 275 |
| Unrestricted | 481 | 962 | 28,052 | 0 |
| **Total** | **1,753** | **3,226** | **516,698** | **615** |

The [index proof](Archive.md) fixes the order of the 1,753 distinct entries, including all their coefficients. For each entry the reader stores the reverse subdivision first. It then stores the forward subdivision, or an explicit absence for a tail. Each present subdivision has its own precision flag. The [pair checker](CQC/DiskCollection.lean) rejects a missing forward direction on any other type of entry.

## Three different checks

1. **Shape.** The Lean kernel proves from the generated list that it contains 1,753 rows and 3,226 directions. Neither theorem needs any axioms.
2. **Contents.** A [Lean program](certificates/DirectionReadback.lean) writes the stored strings and flags back out. Its output agrees byte for byte with the input in index order. The source and output digests pin this comparison for reproduction.
3. **Inequalities.** The [integer implementation](DiskArchive.md) checks the cell inequalities on all 516,698 leaves. Inside Lean a proof of success for a particular pair implies the disk bounds on its entire rectangle once the recorded row conditions hold. The first two checks alone establish no cell inequality.

The subdivision check in the [reader](certificates/direction_table.py) is independent of the numerical tests. Each split bisects one of the two rectangle coordinates or the horizontal probe interval. Assign the root weight one and give each child half its parent’s weight. A leaf at depth $d$ then has weight $2^{-d}$. A stack records the children that still need a description. The reader checks that the stack empties exactly at the end of the string and that the leaf weights sum to one. The maximum observed depth is 23. The stack condition rules out a missing child even if other entries in a damaged file have the right total length.

The [kernel proofs at selected indices](OrderedDisk.md) check both the
identity of the table entries and the disk inequalities at those indices.

## Reproduce the comparison

From the pinned Lean 4.19.0 project, use a fresh destination.

~~~sh
lake build CQC.TileLeaves
out=$(mktemp -d)
python3 -IB certificates/direction_regression.py
lake env python3 -IB certificates/direction_archive.py "$out/table"
~~~

The [driver](certificates/direction_archive.py) rebuilds the index from the original records and checks the three compressed archives. It generates the large Lean source locally. The option `--generate-only` stops before compilation. The [regressions](certificates/direction_regression.py) check a single leaf, a tree with two different cuts, a reversed input order and a missing forward direction on a tail. They also reject 15 damaged inputs, including a duplicate, a missing child, a spurious tail direction and an invalid precision flag.

Nazeeh Abdul-Hadi directed the research. OpenAI Codex prepared the disk estimates, the integer and Lean checkers, and a separate reconstruction of the ordered table.
