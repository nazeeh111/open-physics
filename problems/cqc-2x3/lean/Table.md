# One finite test for the middle of the proof

[The proof in the paper](../paper/cover.pdf) · [All-rank applications](PhysicalReplay.md) · [How the index works](Archive.md) · [Matrix data](MatrixArchive.md) · [Disk data](DirectionTable.md)

The input is a fixed collection of integers and subdivision trees. The test takes no state, no basis and no continuous parameter. Lean proves that a successful result supplies the rectangle estimates used in the proof. **Certifying that result inside Lean is a separate task.**

## What one row means

The two coordinates of a rectangle are the absolute means of the two qubit measurements, using scores $+1$ and $-1$ and putting the smaller mean first. These are means before conditioning on the qutrit. A single pair of means can come from many different states. The row therefore has to work for an entire family of conditional distributions.

For the entry at index $i$ the [checker](certificates/CQC/RowChecks.lean) asks two questions.

1. Do both matrix inequalities hold throughout the proposed subdivisions? The [matrix program](MatrixExecution.md) checks nine controls for each of two matrices at every leaf of the proposed tree. Lean proves that its integer calculation has exactly the same result as the mathematical test.
2. Does the scalar support estimate hold over the entire disk of conditional means? The [disk program](DiskArchive.md) checks both orders on bounded and unrestricted rectangles. On a tail rectangle the estimate needs only the reverse order.

The [discrete conditions](RectangleChecks.md) on the weights, moments and costs are already proved on all records. The two numerical tests use the same record and the same address. The index proof shows that these addresses account for all 5,421 visits in the geometric cover. This is why covering a different list of 1,753 rectangles would be insufficient.

## The exact remaining equality

In the namespace `CQC.Cover.Boxes.Recorded.Concrete` the [assembly](certificates/CQC/ArchiveTable.lean) defines a Boolean, a quantity whose value is true or false. The equality to certify is

~~~lean
Concrete.passed = true
~~~

The theorem `all_rows` says this is equivalent to success of `row i` for every $i$ from 0 to 1,752. The theorem `exact_tests` expands it into the original mathematical tests on both tables. The theorem `tiles` supplies the estimates from this equality. A rejected row would disprove the equality for these data. It would give no counterexample to the entropy inequality.

| Verification | What it establishes |
|---|---|
| [Lean row theorems](certificates/row-checks-axioms.txt) | The two successful calculations imply the trial conditions at every admissible point of the entry. |
| [Lean table theorems](certificates/archive-table-axioms.txt) | Every indexed result is required. Together they imply the cover conditions. |
| [Independent matrix calculation](MatrixArchive.md) | All 100,944 controls pass using unbounded integers. |
| [Independent disk calculation](DiskArchive.md) | All 3,226 directions pass on 516,698 leaves using checked integer arithmetic. |

The two independent calculations are external to the Lean kernel. None of their return values is introduced into Lean as an axiom. The paper has its own [finite verification](../checks/cover/README.md). Its subdivision counts differ because the Lean tests use different enclosures and subdivisions.

## Proofs at actual table addresses

The [first complete example](certificates/CQC/FirstRow.lean) uses address 1,272, counting from zero. It is record `U01_0001`. The [matrix identification](certificates/CQC/AddressU01At0001.lean) checks the four series lengths and all 18 pivot orders against the packed entry. The two disk proofs use the strings selected by this very address. The [earlier proof on the same rectangle](VerifiedU01.md) used different approximations for the disk. A proof of the same geometric bound alone cannot justify replacing one string by another.

The theorem `First.row_ok` proves that both tests pass on this row. The [second complete row](certificates/CQC/NextRow.lean) is at address 1,282. It uses the [matrix proof](certificates/CQC/AddressU01At0011.lean) and both [text-based disk proofs](certificates/CQC/DiskPairU01_0011.lean) for record `U01_0011`. Lean checks the strings, the precision in each direction and the address. The theorem `Next.remaining` removes both rows from the global condition, leaving 1,751 addresses.

At address 1,023, record `T02_0008`, the [matrix proof](certificates/CQC/MatrixT02At0008.lean) and its [link to the table](certificates/CQC/AddressT02At0008.lean) establish the matrix part. The [reports](certificates/ordered-rows-axioms.txt) list the dependencies of these deductions.

The [replay program](certificates/ordered_rows.py) regenerates all three matrix proof sources from the ordered data and compares them before compiling. After the setup in the next section, run the following command with a new directory.

~~~sh
lake env python3 -IB certificates/ordered_rows.py "$out/individual"
~~~

This run has 121 modules and 73 declaration reports. The option `--generate-only` checks the assembly of the inputs and stops before compilation. An additional numerical run of the [compiled Lean matrix program](certificates/RunMatrices.lean) matched all 1,753 rows and 5,608 leaf counts. The output includes all four endpoints of every rectangle. This run is independent of the proof of the selected rows.

## Reproduction

Start in the Lean 4.19.0 project. The [driver](certificates/run_table.py) regenerates 110 modules and checks the expected dependency reports. The standard project contains the remaining imported modules. Use a fresh output directory.

~~~sh
lake build CQC.TileLeaves CQC.VisitIndex CQC.ClosedEntry CQC.DiskCollection CQC.OutputCheck
out=$(mktemp -d)
lake env python3 -IB certificates/run_table.py "$out/check"
~~~

To run additional numerical checks in the same invocation, append one of the following options.

| Option | Effect |
|---|---|
| `--generate-only` | Prepare the inputs and stop before running Lean. |
| `--records B01_0001 T01_0002 U01_0001 U01_0011` | Compile and evaluate four rows covering all three calculation types. |
| `--all` | Compile and evaluate the entire table. This can take substantial time. |

The [Lean program](certificates/RunTable.lean) reports an index only after both tests succeed. The driver verifies the index, all four endpoints, the matrix leaf count and the number of disk directions before accepting a line. The four examples use 72 control matrices and seven directions with 175 disk cells. Numerical execution is useful for finding a bad input. The dependency reports distinguish it from a theorem about the result.

Nazeeh Abdul-Hadi directed the research. OpenAI Codex developed the matrix and disk checkers in coordinated sessions, proved the common implication and independently reconstructed the ordered inputs.
