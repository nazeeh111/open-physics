# Verification record

The manuscript and the exact proof data travel together in [qutrit.tar.gz](paper/arxiv/qutrit.tar.gz). The [verification commands](checks/README.md) need no search cache. They abort on a failed check. Each checker uses the mathematical reduction specified in the [paper](paper/qutrit.pdf).

## Rebuilding the paper

All 53 archive members matched the source and certificate files. Three pdfLaTeX passes on the extracted files gave the 45-page PDF. The build script checks the log for missing characters, warnings and box diagnostics. All 45 rendered pages were visually inspected.

| File | SHA-256 |
| --- | --- |
| [Source](paper/arxiv/qutrit.tar.gz) | `797f27c4d3ed82919549388a74139b4f652d3428e4f165d3e234a7fb806816f4` |
| [PDF](paper/qutrit.pdf) | `1c5bea769d5c5b5671e35f09c689e106a2a5f18ae1664b9806c66f6e6349cdd4` |

## Exact finite calculations

- Graph enumeration gives 1,044 isomorphism classes, 180 eligible classes, four representatives and 508 translate labels. The four line counts after reduction are 7, 13, 15 and 17. The numbers of integer elimination records are 230, 1,949, 514 and 2,711.
- The moment bounds use 162 positive forms in the unrestricted global calculation. The fixed-support certificates reconstruct inequalities on a distinguished pair, triple and complementary four sites. The check on three lost qubits also verifies the direction of rounding in the two recovery bounds.
- The quotient calculations use 877, 872, 334 and 439 moment variables for the four cases requiring integer certificates. The product-unitary support test covers 114,919 coefficient lists. The final order test treats 409 remaining spectra.
- All 60 three-copy matrices of Section 16 are positive semidefinite, with rank sums 57, 47 and 46. For Section 17 the 2,339 integer numerators pass the alternating trace, all 7,890 low-support coefficient equations and all 64 products of weight sums. The 918 exact matrix checks give rank sums 2,586, 2,288, 1,197, 2,128, 1,739 and 1,469 in the order of equation (17.3). These checks certify a truncated functional.
- Two independent Pauli actions check the sign examples. The expected full-code failures are `IIIIIIX` and `IXXIIII`. The direct Gaussian-integer checker also accepts a two-column code with no failures. All 15 deliberate corruptions in [negative.py](checks/negative.py) were rejected.

## Independent checks and formal coverage

Separate reviews used fresh contexts to test the mathematical reductions and finite certificates. Among other cross-checks, an independent implementation enumerated all $4^7$ Pauli labels for the split identities. The four-copy review rebuilt the site contractions and used a different basis to check the six matrix families by integer congruences. A randomized evaluation provided an additional consistency check on saved intermediates. The exact replay in the archive computes the tensors directly and does not use that randomized check. These reviews were performed with AI assistance and carry no external peer-review status.

The [Lean acceptance file](lean/Acceptance.lean) checked 32 declarations with axioms confined to `propext`, `Classical.choice` and `Quot.sound`. The [coverage table](lean/README.md) identifies the parts of the argument that still depend on paper proofs and finite arithmetic.

## Search controls

The [recorded numerical search](search/observations.json) contains 96 stages. Loading them checked the saved data and skipped every completed optimization. The independent [score calculation](search/inspect_trace.py) recovered total squared defect 1.1042406163 for the saved best columns. This matrix fails the code conditions. No numerical residual or convergence report is used in the finite proofs.
