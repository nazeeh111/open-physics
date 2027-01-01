# Replay tables for the full inequality

[Full preprint](../../../paper/cover.pdf) · [Source bundle](../../../paper/arxiv/cover.tar.gz) · [All verification commands](../README.md) · [Summary](results/summary.json)

Each line in the [26 tables](results/) records a successful test on a whole closed rectangle. The inputs include both settings and all ranks through the analytic reductions in the paper. The columns give the group and one-based record number, four integer endpoints in units of $10^{-8}$, the leaf count, the node count, the greatest depth and the number of disk intervals visited. The [Lean map](../../../lean/Hosted.md) numbers the rectangles from zero after sorting the group names.

| Group | Rectangles | Matrix leaves | Disk intervals |
|---|---:|---:|---:|
| Two bounded scores (B) | 992 | 4,287 | 1,855,906 |
| One scaled score (U) | 481 | 819 | 123,058 |
| Tail (T) | 280 | 494 | 61,596 |
| **Total** | **1,753** | **5,600** | **2,040,560** |

The subdivision trees have 9,447 nodes in total. The coverage calculation uses 250 horizontal strips, with 129 secant tests. These counts describe the C++ interval checker. The [separate Lean calculations](../../../lean/Table.md) can split the same rectangles differently.

### Read the records

From the project directory `problems/cqc-2x3`, use Python 3.11 or later.

~~~sh
python3 -IB checks/cover/replay-tables/compare.py
~~~

The [reader](compare.py) verifies the archive digest, matches all 1,753 sets of endpoints in their original order, recomputes group totals and checks the union with the published sweep. It also verifies the SHA-256 digest of each output table. This is a check of the recorded outputs and of coverage.

### Repeat the arithmetic

Install a C++20 compiler as described in the [reproduction notes](../README.md). Choose a new working directory for the results. The example assumes that `../cqc-replay-results` does not exist.

~~~sh
python3 -IB checks/cover/replay-tables/ledger.py ../cqc-replay-results --jobs 1
python3 -IB checks/cover/replay-tables/compare.py ../cqc-replay-results
~~~

The [driver](ledger.py) extracts and checks the paper archive, regenerates the two Lean input tables, runs the auxiliary calculations and controls, compiles the published interval verifier and checks every group. It writes the compiler output, extracted inputs and tables in the chosen directory. It checks the catalogue of 77 fixed comparisons and repeats the coverage calculation. The same table digests are expected for every permitted job count.

The input files match the [published proof inputs](https://github.com/nazeeh111/open-physics/tree/14fe859f41592c1723ee6e99995e13a439dea687/problems/cqc-2x3/checks/cover). The summary digest is `988394bb4d439b0aabbc0d801f2b2c2801dd58eed0a8e387f157eb2c320202b8`. The verification programs do not call a network service or a numerical optimizer.
