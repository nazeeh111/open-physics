# One finite test for the middle of the proof

[The proof in the paper](../paper/cover.pdf) · [All-rank applications](PhysicalReplay.md) · [How the index works](Archive.md) · [Matrix data](MatrixArchive.md) · [Disk data](DirectionTable.md)

The input is a fixed collection of integers and subdivision trees. The test takes no state, no basis and no continuous parameter. Lean proves that a successful result supplies the rectangle estimates used in the proof. **Certifying that result inside Lean is a separate task.**

**Bounded comparisons.** The [two matrix identities](Triangle.md) recover all 98 entries from 29 direct evaluations, symmetry and exact zeros. This changes the calculation while preserving the proof statement and the original rounding.

**Kernel coverage.** The [larger assembly](Current.md) verifies both tests at 1,049 distinct addresses. The [physical application](certificates/current/CQC/CurrentRelease.lean) proves the inequality, equality cases and a test on the qubit marginal. The [equivalence `CurrentRows.remaining`](certificates/current/CQC/CurrentRows.lean) leaves exactly 704. The [734-row theorem](Reach.md), [327-row theorem](CheckedRows.md) and the [26-row subcover](Filled.md) remain available for independent replay.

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

In a separate numerical run, the [compiled Lean disk checks](DiskArchive.md#compiled-direction-checks) accepted all 3,226 directions. Both independent calculations and the compiled execution are external to the Lean kernel. None of their return values is introduced into Lean as an axiom. The paper has its own [finite verification](../checks/cover/README.md). Its subdivision counts differ because the Lean tests use different enclosures and subdivisions.

## Proofs at actual table addresses

The [first complete example](certificates/CQC/FirstRow.lean) uses address 1,272, counting from zero. It is record `U01_0001`. The [matrix identification](certificates/CQC/AddressU01At0001.lean) checks the four series lengths and all 18 pivot orders against the packed entry. The two disk proofs use the strings selected by this very address. The [earlier proof on the same rectangle](VerifiedU01.md) used different approximations for the disk. A proof of the same geometric bound alone cannot justify replacing one string by another.

The theorem `First.row_ok` proves that both tests pass on this row. The [second complete row](certificates/CQC/NextRow.lean) is at address 1,282. It uses the [matrix proof](certificates/CQC/AddressU01At0011.lean) and both [text-based disk proofs](certificates/CQC/DiskPairU01_0011.lean) for record `U01_0011`. Lean checks the strings, the precision in each direction and the address. The theorem `Next.remaining` removes those two rows from the global condition.

The [interval proof](certificates/interval_replay.py) verifies address 1,273 as well. It checks the packed matrix input and both disk directions for `U01_0002`, then joins its result to `First.row_ok`. The [three-row theorem](certificates/CQC/ThreeRows.lean) combines this pair with `Next.row_ok`. Its equivalence `Concrete.remaining` removes the first three certified addresses. The [picture of these rows](PhysicalReplay.md) shows why consecutive addresses need not be neighbors in the plane.

The [next three calculations](SixRegions.md) add a bounded row and two adjoining rows. The [six-row theorem](certificates/CQC/SixRows.lean) combines them with the first three. Each calculation uses the actual packed entry and the recorded disk directions. The [generator](certificates/six_replay.py) includes a separate mode for the consequences for density operators.

At address 1,023, record `T02_0008`, the [matrix proof](certificates/CQC/MatrixT02At0008.lean) and its [link to the table](certificates/CQC/AddressT02At0008.lean) establish the matrix part. The [reports](certificates/ordered-rows-axioms.txt) list the dependencies of these deductions. The [split disk proof](SevenRegions.md) now supplies the other calculation. This [earlier combination](certificates/CQC/SevenRows.lean) certifies seven addresses.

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

## Kernel proofs for a range of addresses

Give the [interval driver](certificates/interval_replay.py) the first address and the address immediately after the last one. For instance, the following command verifies the two actual entries 1272 and 1273 after the setup above.

~~~sh
lake env python3 -IB certificates/interval_replay.py "$out/pair" 1272 1274
~~~

The pair uses 118 modules and 55 declaration reports. The [additional reports](certificates/interval-axioms.txt) cover the interval rules and both entries. At 1272 the driver reuses the expanded proof of the first row. At 1273 it generates a [matrix proof](certificates/CQC/ProofMatrix1273.lean) and a [disk proof](certificates/CQC/ProofDisk1273.lean) by kernel reduction. The [join](certificates/CQC/Range1272To1274.lean) gives the [interval theorem](certificates/CQC/IntervalConclusion.lean). The driver compares all four generated sources byte for byte with the published files. The matrix proof was also replayed independently in a Lean environment containing its imports. The [application to all three rectangles](PhysicalReplay.md#reproduction) uses a larger set of imports.

By default the program reuses the first proof whenever address 1272 occurs. It generates both tests at every other address. Pass `--recompute` to generate both tests at 1272 as well. A block of at most 16 addresses becomes a theorem `Segment lo hi`. It says every address $i$ with $\mathrm{lo}\le i<\mathrm{hi}$ passes. The [joining lemma](certificates/CQC/RowIntervals.lean) requires the right endpoint of one interval to be the left endpoint of the next. For example, proofs on $[0,3)$ and $[4,6)$ cannot be joined across the missing address 3.

To inspect the schedule for the entire table without carrying out the arithmetic, run

~~~sh
python3 -IB certificates/interval_replay.py "$out/plan" 0 1753 --generate-only
~~~

The schedule contains 3,729 modules, including 110 blocks. We checked the coverage and the final joining argument with the block statements as explicit hypotheses. **The remaining work is to certify the arithmetic inside the blocks.** Removing `--generate-only` asks Lean to perform those reductions. Even one row can take substantial time. Only a successful proof for $[0,1753)$ would supply `all_passed`. No run reads numerical results into a proof.

Nazeeh Abdul-Hadi directed the research. OpenAI Codex developed the matrix and disk checkers in coordinated sessions, proved the common implication and independently reconstructed the ordered inputs.
