# Checking five possible outcomes

This is a necessary condition for each word of a **pure** seven-qubit code of dimension at least three. We assume all 210 one-site and two-site compressions vanish. The codeword measurements may be entangled, and the two companion columns have arbitrary complex entries. The calculation does not exclude a code with larger measurement support or a code with nonzero scalar means.

## Running the calculation

Use Python 3.11 or later and a C++17 compiler with signed 128-bit integers and overflow trapping. Only the Python standard library is needed. The compiler defaults to `c++`. Set `CXX` to a compiler path if needed. From the directory containing the `checks` and `audit` folders, run

~~~sh
python3 -IB checks/run.py --audit
~~~

With no options the program checks every case, including the integer certificates. The audit option adds the independent dimension checks, signed permutations and polynomial calculations. It performs both passes in one invocation.

For a long run, add `--resume my-cache` using a fresh directory that you control. Run the same command again to reuse its completed steps. A cache stores the case list and results for completed cases. Input fingerprints and checksums detect changes. Use a new directory when the source or mode changes. An independent replay should use no cache. A partial run may specify `--cases 2 3 17` for the three binomial restrictions. Case numbers start at zero. Use `--cases 100` to replay the example worked out in the paper. With `--audit` the checker identifies all three displayed components by their physical site pairs and graph labels, and checks their cancellation. Use `--report result.json` with a new filename to record summaries and row digests. Reports are never read as proof inputs.

## Expected results

| Calculation | Checked count |
| --- | ---: |
| Labelled graphs | 2,097,152 |
| Representatives after the proposed maps | 106,411 |
| Supports without a small check | 47,577 |
| Graded nullspaces | 95,841 |
| Retained supports | 81 |
| Cases for the reference amplitudes | 106 |
| Insufficient free support | 41 |
| Spin contradiction | 1 |
| Exclusion by minors | 64 |
| Integer systems | 764 |
| Equations | 48,154 |
| Verified combinations | 1,654 |

The full report has SHA-256 `1707a3c30a50b60ff1236254454f298917ee9532ff9ea0378dd47e6dc22c14e3`. This fingerprint is for comparing runs. It cannot establish correctness by itself.

## What is checked

- `bases.cpp` verifies graph coverage and the proposed maps in `maps.txt`. Each graph record begins with its label and the number of linear maps. The following rows give the seven images of the coordinate vectors, in order from the low bit. No automorphism search is needed to check this input.
- `cases.cpp`, `linear.hpp`, `square.hpp` and `lift.hpp` derive the conditions on phases, probabilities and squares. With the audit enabled, `independent.hpp` checks each proposed large kernel by exact integer dot products and two independent lower bounds on rank over a prime field.
- `words.py` and `algebra.py` choose polynomial coordinates for the companions. `minors.py` builds the cubic and spin equations. `finish.py` computes integer combinations and verifies them against the input rows, then uses the support test again.
- The three audit modules start from physical signed permutations, form the graph actions and compare the cross and cubic coefficients. They use different polynomial arithmetic and independently verify the determinants and integer combinations. They share the case split and read the proposed pivot choices. They do not classify the amplitude cases a second time.

The proofs of the reductions and the necessary inputs from the earlier papers are part of the manuscript. The programs verify the finite deductions made with those inputs.
