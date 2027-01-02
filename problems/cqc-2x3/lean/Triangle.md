# Checking two bounded matrices with 29 entries

At each leaf of a bounded comparison, Lean has to identify two $7\times7$ matrices. Each entry is a quadratic polynomial in the local coordinates together with an interval for its error. Its coefficients are signed integers in units of $2^{-43}$. The following argument saves expensive evaluations while checking **every one of the 98 proposed values**.

## Why 29 are enough

The operation used for multiplication rounds all ten quadratic coefficients and enlarges the error interval. [JetReflection.lean](certificates/CQC/JetReflection.lean) proves that swapping the factors preserves the stored answer exactly. The proof includes negative entries, ties, zero and unit shortcuts. For the error term, the discarded high-degree terms have size

$$
L(p)Q(q)+Q(p)L(q)+Q(p)Q(q),
$$

where $L$ and $Q$ sum absolute linear and quadratic coefficients. This expression and the two contributions from the errors are symmetric. Thus the implementation respects the symmetry of the catalogue, even after rounding.

A direct kernel decision checks the support of all 44 bounded records in both orientations. Numbering coordinates from zero, the following upper entries can be nonzero.

| Row | Columns in $N$ | Columns in $D$ |
| --- | --- | --- |
| 0 | 0, 1, 2, 4 | 0 through 6 |
| 1 | 1, 3, 4 | 1 through 6 |
| 2 | 2 | 2, 3, 4 |
| 3 | 3 | 3, 4 |
| 4 | 4 | 4 |
| 5 and 6 | none | none |
| Total | 10 | 19 |

[JetTriangle.lean](certificates/CQC/JetTriangle.lean) proves recovery for every proposed matrix. On the other 27 upper entries the verifier checks zero, and on the 42 lower entries it compares proposed values with their transposes. Only after these checks does the theorem identify the full matrix. Symmetry of the proposed data is never an assumption.

## Evidence and scope

The [Linux run](https://github.com/nazeeh111/open-physics/actions/runs/53217064412/job/164798825141) at [239b6a07](https://github.com/nazeeh111/open-physics/commit/239b6a0724b3c07d1659399288ada9f85a608b89) proved the entire **matrix decision** at address 560, record `rB03_0153`. The guard, leaf data, both positivity tests, two matrix identities, leaf assembly and root require eight generated modules, down from twenty for that record. The number of modules measures the size of the proof schedule. Execution time depends on the inputs and the machine.

The [receipt](certificates/triangle-report.json) records the two helper files and all eight generated inputs. An independent Mac generation matched all ten source hashes. The two helpers and the first three generated modules also produced identical compiled hashes on macOS and Linux. The separate [probe](certificates/triangle-sample/CQC/TriangleSmall.lean) checks a zero table and rejects inconsistent lower, structural-zero and diagonal entries. The helpers and the two probe modules replayed with 69 declarations, zero repeats and zero exclusions. The independent [second probe](certificates/triangle-sample/CQC/TriangleLarge.lean) covers the other matrix of the same example.

This experiment supplies one matrix decision. The [disk decision and combined theorem](Table.md) remain separate obligations. The [734-row result](Reach.md) keeps its original selection.

## Reproduce

From this directory, use Python 3.11 or later. The standard library suffices.

~~~sh
trial="$(mktemp -d)/proof"
python3 -IB certificates/test_triangle.py --export "$trial"
cat "$trial/order.txt"
~~~

The script compares five real records with the previous scheduler and checks that damaged schedules and changed sources are rejected. The export has the two helper files first, then the matrix proof in dependency order. To compile it use Lean 4.19.0 with the matching project library through [BlockAssembly](certificates/CQC/BlockAssembly.lean). The [original numerical job](https://github.com/nazeeh111/open-physics/tree/239b6a0724b3c07d1659399288ada9f85a608b89/.github/workflows) records the exact pinned environment. The sample directory includes a separate input module for the two probes. Source comparisons alone establish no theorem.

Nazeeh Abdul-Hadi directed the research. The physical proof session of OpenAI Codex developed the exact reflection and support proofs, the generator, the Mac tests and the independent reconstruction. The numerical proof session integrated the schedule and completed the Linux calculation.
