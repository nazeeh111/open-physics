# Checking the five-check exclusion

This calculation tests a necessary condition on one encoded vector. It allows arbitrary complex companions and nonzero scalar error compressions. The pure case is a cited earlier theorem. The paper lists all further inputs in its first section. Success here does not decide the existence problem.

## Reproduction

From the parent of this directory use Python 3.11 or later on a little-endian machine with a C++17 compiler supporting signed 128-bit integers and overflow trapping. The only Python dependencies are in the standard library. The default compiler is `c++`. Set `CXX` to the compiler executable if necessary.

~~~sh
python3 -IB checks/run.py
python3 -IB audit/verify.py
~~~

Inside the source bundle run these from `anc`. Check the exit status and the last lines. A restricted run or a partial log gives only that coverage. Each command compiles its own temporary executables. The first command runs the case analysis and includes the independent integer certificate checker. The second rebuilds the operator coefficients and compares equation rows. It relies on the same case definitions and rational bases.

For a shorter test try the four probability arguments and one of the systems with changing pivots.

~~~sh
python3 -IB checks/run.py --groups 11 20 67 87 88
~~~

To resume a long local check choose two fresh local directories. Repeat the same command after an interruption. Omit `--resume` for independent reproduction. Checkpoint files bind group inputs and source hashes. They are trusted local summaries, so a fresh check should never take checkpoints from a third party.

~~~sh
python3 -IB checks/run.py --resume work-main
python3 -IB audit/verify.py --resume work-audit
~~~

## Expected results

| Check | Expected coverage |
| --- | --- |
| Graph generation | 2,097,152 labelled graphs screened, with 505,560 in three retained orbits |
| Mapping to representatives | 8,001 verified binary maps to 198 check spaces |
| First restriction | 770 possible mean patterns in 129 groups on 65 spaces |
| Whole groups | 63 basic and 3 refined minor calculations |
| Remaining groups | 63 groups with 97 branches, including 12 groups with none |
| Branches | 39 phase contradictions, 7 intersections, 32 marked-minor tests, 13 product cases, 2 untouched-site cases, 4 arguments by sectors |
| Integer proof replay | 155 systems, each verified in memory, counting later passes after deletions |
| Additional audit | 103 marked-minor systems, 178,992 normalized equations and 10,970 target forms |
| Matrix coefficients | 45,271 product entries and 14,875 untouched-site entries |

The paper explains how the four sector arguments use the data verified by `sectors.py`. The analytic arguments and the reductions to the finite calculation still require mathematical review.

## What the files do

* `roots.cpp` generates labelled graphs and checks the three orbits. `cover.cpp` proposes changes of generators. `coverage.py` verifies each map on the full binary space and checks the small two-qubit incidence tables.
* `pauli.py`, `sieve.py` and `branches.py` implement the error actions, sign and rank tests, and division by missing joint outcomes. `rays.py` uses Gaussian integers for the simultaneous eigenvectors. It checks all relevant signs.
* `cells.py` supplies bases for the marked minors. `lift.py` chooses the reduction steps. `integer.py` supplies positivity and support tests, with rejection controls for corrupted proof instructions.
* `engine.cpp` generates marked-minor equations and finds discrete elimination instructions. `proof.cpp` starts from the original equations. It reconstructs each accepted pivot, each use of positivity and each successful zero test with a separate integer implementation. Failed rank searches have no evidentiary role.
* `frame.py`, `angles.py` and `free.py` produce the smaller systems. `audit/operators.py` checks their underlying forms by explicit matrix multiplication. `audit/identities.py` compares formal monomials. `audit/rows.py` builds equations from all physical errors and compares the normalized rows and targets to the compiled generator.

The two text inputs are proposed representatives and choices of method. The programs verify coverage and never use a search result as a contradiction. The compact `replay.json` records one fresh run for comparison. It is never read by the proof. To make a new record use `--report new.json` with the first command and a previously unused filename.

The record has a geometry header and an array of group records. A group records its number, graph and plane key, type, method, number of patterns, branch summaries and integer systems. Each system records the variable, equation and target counts, pivot method, input digest, final pivot count, skipped operations, length of the instruction stream in integers, and number of proved targets. A skip only weakens the calculation. A valid verification requires all branches to close. Compiler or traversal differences can change intermediate counts and byte digests.
