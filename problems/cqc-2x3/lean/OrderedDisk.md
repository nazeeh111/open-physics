# Checking selected rows of the ordered disk table

[Full table](DirectionTable.md) · [Cell inequalities](DiskChecks.md) · [Kernel replay](certificates/ordered_disks.py) · [Dependencies](certificates/ordered-disk-axioms.txt)

A successful computation on a named rectangle can be used in the
complete proof only if it refers to the same rectangle and the same
input data. The order of the compressed files need not match the
order of the geometric cover. Lean checks the two identifications
separately.

## Verified rows in this replay

| Index from zero | Record | Forward cells | Reverse cells |
| ---: | --- | ---: | ---: |
| 72 | [B01_0073](certificates/CQC/AtDiskB01_0073.lean) | 29 | 25 |
| 1,282 | [U01_0011](certificates/CQC/AtDiskU01_0011.lean) | 16 | 17 |

Each row has three proofs.

* `record_eq` checks the full entry at that index, including the
  coefficients.
* `pair_eq` checks the strings and precision choices of both directions.
* `success` transfers the previously checked pair computation to that
  row in the ordered table.

The first two facts are definitional equalities. The last one reuses
the [bounded](certificates/CQC/DiskPairB01_0073.lean) or
[unrestricted](certificates/CQC/DiskPairU01_0011.lean) proof. It establishes
the actual value of the disk test at that index.

[OrderedDisk](certificates/CQC/OrderedDisk.lean) defines the test on
a list of indices and proves that concatenating successful lists
preserves success. It also proves that the full disk assertion is
equivalent to the assertion on indices outside a successful list.
[SelectedDisks](certificates/CQC/SelectedDisks.lean) applies this to
the two rows above. The resulting equivalence leaves all other indices
explicit. The [matrix test](MatrixArchive.md) is a separate requirement,
even for the two rows in this calculation. The [integer replay](DiskArchive.md)
checks all 3,226 disk directions outside the Lean kernel.

## How to reproduce the two rows

From the pinned Lean project use a new directory. The command below
regenerates the entries, itinerary, complete table, both pairs and
their proofs. The kernel checks can take much longer than generation.

~~~sh
lake build CQC.VisitIndex CQC.TileLeaves CQC.DiskCollection
out=$(mktemp -d)
lake env python3 -IB certificates/ordered_disks.py "$out/checked" B01_0073 U01_0011
~~~

The program checks the regenerated sources against the public files,
then compares Lean's dependency report with the archived one.
Use `--generate-only` to reproduce the proof inputs without calling
Lean. The two labels can be supplied in either order. A different list
requests new proof calculations. Each chosen tail has one direction
and an explicit absence for the forward direction. A missing record,
a duplicated label or a label outside the itinerary fails the run.

Nazeeh Abdul-Hadi directed the project. OpenAI Codex developed the
disk checks and the ordered proofs in coordination with the
construction of the geometric index and the ordered input table.
