# Executing the Lean matrix test

[Input data and readback](MatrixArchive.md) · [Test on one entry](CQC/OutputCheck.lean) · [Indexed test](certificates/CQC/MatrixExecution.lean) · [Theorem list](OutputAcceptance.lean)

## What the equality of tests means

The proof of the [matrix bounds](MatrixChecks.md) carries two kinds of data together. Every quantity has an integer enclosure and a real-valued function. A proof connects the enclosure to the function at every point of the current rectangle. This representation is useful in the proof but the numerical test reads only the integer fields.

The [projection](CQC/MatrixCache.lean) drops the real function and its proof, keeping the same integer polynomial and remainder. For any record $r$ and input $p$, Lean proves the Boolean equality

~~~lean
Output.test r p = Enclose.Words.test r p
~~~

No positivity assumption enters this equality. It holds for short series, unsuccessful pivot choices and degenerate input as well. A proof of success on a particular record, together with its verified corner conditions, implies that both matrices are positive semidefinite at every admissible point.

### Commuting the arithmetic with projection

Let $\pi$ keep the integer fields. By construction $\pi(a+b)=\pi(a)+\pi(b)$ and $\pi(ab)=\pi(a)\pi(b)$ with the same two shortcuts for zero and one. The product on the right includes all rounding and remainder calculations. The [finite sums](CQC/MatrixCache.lean) commute with $\pi$ by induction. This proves preservation of the [moment and coefficient formulas](CQC/OutputForms.lean) and the [trial costs](CQC/OutputCosts.lean). The [assembly](CQC/OutputAssembly.lean) then treats each of the three systems separately. In particular, the unrestricted matrix carries the credit numerator and requires no reciprocal of the smaller mean.

### Computing each Schur update once

Evaluating a residual matrix as a function can repeatedly expand earlier Schur updates. The executable version first stores its entries in a square array. The lemma `store_eq` says that reading the stored vectors gives exactly the original function. The storage function returns nested vectors directly. Keeping them separate from the lookup function prevents rebuilding a row at every lookup. Induction over the remaining pivots shows that the [stored calculation](CQC/MatrixCache.lean) has exactly the same result as the [original recurrence](CQC/DyadicEliminate.lean), even for an empty pivot list. The separate requirement that all coordinates occur still applies. The [border and selection identities](CQC/OutputBorder.lean) carry this result through to the two control tests.

## Checking the proofs and running the program

From the pinned Lean 4.19.0 project, use a new output directory.

~~~sh
lake build CQC.OutputCheck CQC.VisitIndex CQC.TileLeaves
out=$(mktemp -d)
lake env lean -s131072 -DwarningAsError=true OutputAcceptance.lean > "$out/report"
cmp output-axioms.txt "$out/report"
lake env python3 -IB certificates/run_matrices.py "$out/sample"
~~~

The [driver](certificates/run_matrices.py) regenerates the records and the ordered itinerary, the [index](Archive.md), and the table of proposed calculations. It checks the dependencies in the reports for the [index](certificates/matrix-index-axioms.txt), [table](certificates/matrix-table-axioms.txt) and [three application theorems](certificates/matrix-execution-axioms.txt). The default selection contains one record of each type. Other valid labels or the entire list can be requested explicitly.

~~~sh
lake env python3 -IB certificates/run_matrices.py "$out/selected" \
    --records B01_0001 T01_0002 U01_0001 U01_0011
lake env python3 -IB certificates/run_matrices.py "$out/complete" --all
~~~

The [small regression](certificates/RunMatrixControls.lean) uses the three default records directly. After running the default example above, reuse its library as follows.

~~~sh
lake env sh -c 'LEAN_PATH="$1/lib:$LEAN_PATH" lean -s131072 -j1 -DwarningAsError=true --run certificates/RunMatrixControls.lean' sh "$out/sample"
~~~

Each line gives the label, the Boolean answer and elapsed milliseconds. The three original inputs must return true and the three damaged ones must return false. The program exits with an error on any mismatch.

The full run can take substantial time. The [program](certificates/RunMatrices.lean) prints a line only after a successful evaluation. The driver checks every address, the four coordinates of its actual record and the number of leaves in that record. A full run must cover all 1,753 addresses and 5,608 leaves. Input generation alone is available with `--generate-only`.

On the four labels in the example above, the program accepted each index and reproduced the four endpoints and the leaf count. Together these four rows require 72 control matrices. Separately, replacing each of the three sample pivot schedules by a row of zeros gave three rejections. These are tests of the program.

Numerical execution does not add a proof of the returned value to the Lean environment. For a proof of success on an individual rectangle, see the [kernel calculations](MatrixTrials.md). No compiled return value is introduced as an axiom.

Nazeeh Abdul-Hadi directed the research. OpenAI Codex implemented the integer projection and its proof, using the trial data and analytic estimates of the [computer-assisted proof](../paper/cover.pdf).
