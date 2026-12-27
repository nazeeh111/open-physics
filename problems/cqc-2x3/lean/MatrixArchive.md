# Matrix certificates for the 1,753 rectangles

[Data](certificates/matrix-plans.json.gz) · [Integer verifier](certificates/matrix_plans.py) · [Lean checker](CQC/WordPlan.lean) · [Proof of the matrix test](MatrixChecks.md) · [Worked examples](MatrixTrials.md)

The question for each rectangle is whether two real symmetric matrices are positive semidefinite throughout it. Subdivision makes the interval bounds tighter. On each smaller rectangle the verifier tests nine Bernstein controls for each of the two matrices. Passing all eighteen is sufficient. A failed bound can mean that the enclosure was too wide.

The [executable Lean test](MatrixExecution.md) uses integer fields and caches the intermediate matrices. Lean proves it agrees with the full test on every input, including an input that fails.

## What passed

The separate calculation with unbounded Python integers gave the following results. The rightmost column gives the smallest lower endpoint encountered during elimination, multiplied by $2^{43}$.

| Trial | Rectangles | Original leaves | Final leaves | Matrix orders | Least pivot numerator |
|---|---:|---:|---:|---:|---:|
| Bounded | 992 | 4,287 | 4,294 | 5 and 9 | 712,478 |
| Tail | 280 | 494 | 494 | 4 and 6 | 5,295,822 |
| Unrestricted | 481 | 819 | 820 | 5 and 8 | 14,571,543 |
| Total | 1,753 | 5,600 | 5,608 | | 712,478 |

The calculation tests $18\cdot 5608=100\,944$ control matrices and
$9(14\cdot4294+10\cdot494+13\cdot820)=681\,444$ pivots.
These lower endpoints concern elimination on the controls. They give neither eigenvalue bounds nor entropy gaps.

Lean proves the [number of records and leaves](certificates/matrix-table-axioms.txt) directly from the reconstructed table. A separate readback through Lean reproduced every split, series length and pivot coordinate in order. [Individual kernel proofs](MatrixTrials.md) establish positivity for the specified records. The arithmetic sweep above runs outside the kernel. The [complete implication](Archive.md) still needs the corresponding mathematical tests at every required index.

## Why there are eight more leaves

At the final pivot of one control of the larger matrix in record `rB03_0135`, the original interval calculation gives a lower endpoint of $-127307155/2^{43}$. Its interpolation coordinates are in
$[1/2,3/4]\times[0,1/2]$. The second physical edge is longer, so we cut the second coordinate at $1/4$. Both children include that boundary and together have exactly the original domain. Both inherit the same trial parameters, series lengths and orders. The smallest lower endpoint on the entire refined record is $712478/2^{43}>0$.

The [repair check](certificates/matrix_repairs.py) removes each extra cut, recovers the inconclusive pivot and checks the refined record again. Each of the eight affected records needed just one more cut.

| Record | Leaves before | Leaves after | Least new numerator |
|---|---:|---:|---:|
| B03 0135 | 11 | 12 | 712,478 |
| B03 0139 | 3 | 4 | 634,384,666 |
| B03 0141 | 3 | 4 | 490,509,643 |
| B03 0144 | 8 | 9 | 35,264,999 |
| B03 0145 | 3 | 4 | 413,760,791 |
| B05 0073 | 4 | 5 | 365,348,378 |
| B05 0074 | 10 | 11 | 273,467,209 |
| U09 0042 | 1 | 2 | 242,917,723 |

## What the files contain

The [itinerary](RecordedProof.md) fixes the signed coefficients and weights. The compressed file supplies the proposed subdivision of each rectangle, four series lengths and a pair of pivot schedules at each leaf. The longest proposed expansion uses 32,658 terms. A replay uses the integers in this file directly. Floating point suggestions in the search procedure have no role in accepting a bound.

Each schedule contains nine permutations, one for each pair of control indices $i,j\in\{0,1,2\}$. For a matrix of order $n$, the coordinate at step $k$ is hexadecimal digit $(3i+j)n+k$, counted from the least significant digit. The [decoder](CQC/MatrixWords.lean) drops any digit outside $0,\ldots,n-1$. The [matrix test](CQC/JetMatrix.lean) requires all $n$ coordinates in at most $n$ positions, so omissions and repetitions cannot pass. The [examples](WordExamples.lean) include an empty row and an out-of-range digit.

At pivot $k$, the [interval calculation](CQC/DyadicEliminate.lean) checks a strictly positive lower endpoint for $A_{kk}$ before computing
$$
 A'_{ij}=A_{ij}-\left(A_{ik}/A_{kk}\right)A_{jk}.
$$
Each arithmetic operation encloses its exact real counterpart. The two sides of a symmetric entry can acquire different interval widths after rounding. The integer reader updates each ordered pair of remaining indices. It preserves the displayed order of division and multiplication.

## Reproduction

Run from the pinned Lean project. Python 3.10 or newer suffices for the first three commands. Use a new directory for each output.

~~~sh
out=$(mktemp -d)
python3 -IB certificates/matrix_plans.py "$out/checked"
python3 -IB certificates/matrix_repairs.py
python3 -IB certificates/matrix_regression.py
~~~

The first command takes substantial time. For a quick check of input structure alone, pass `--extract-only` to it. To check the original subdivision and every inherited schedule as well, use a C++20 compiler for the first step below.

~~~sh
python3 -IB certificates/matrix_guides.py "$out/original"
python3 -IB certificates/matrix_plans.py "$out/compared" --original "$out/original" --extract-only
~~~

To verify the input counts and recover the complete decoded stream in Lean 4.19.0, run

~~~sh
lake build CQC.WordPlan
lake env lean -DwarningAsError=true WordExamples.lean > "$out/words"
cmp word-examples-axioms.txt "$out/words"
lake env python3 -IB certificates/matrix_archive.py "$out/lean"
~~~

The [generator](certificates/matrix_archive.py) checks the decompressed input digest, regenerates the [Lean table](certificates/matrix_table.py) and checks the recovered stream against its recorded digest. It has a separate `--generate-only` option. To check one actual matrix decision, for example the first unrestricted rectangle, use

~~~sh
lake env python3 -IB certificates/matrix_replay.py "$out/one" \
  --guides "$out/checked" --group U01 --index 1
cmp "$out/one/reports.txt" certificates/matrix-u01-axioms.txt
~~~

Nazeeh Abdul-Hadi directed the research. OpenAI Codex developed the two matrix constructions, the proofs of the interval tests, the compact inputs and the independent replay. The archived [computer-assisted proof](../paper/cover.pdf) and the [six-page guide](../paper/reader.pdf) describe how the matrix and disk inequalities enter the information bound.
