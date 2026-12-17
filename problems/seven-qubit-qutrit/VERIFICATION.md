# Verification record

The manuscript and the exact proof data travel together in [qutrit.tar.gz](paper/arxiv/qutrit.tar.gz). The [verification commands](checks/README.md) need no search cache. They abort on a failed check. Each checker uses the mathematical reduction specified in the [paper](paper/qutrit.pdf).

## Rebuilding the paper

All 71 archive members matched the source and certificate files. Three pdfLaTeX passes on the extracted files gave the 59-page PDF. The build script checks the log for missing characters, warnings and box diagnostics. All 59 rendered pages were visually inspected.

| File | SHA-256 |
| --- | --- |
| [Source](paper/arxiv/qutrit.tar.gz) | `f418c519316b662f35005d824540a061baa3dd22ca1862f93932c442eeb42a3f` |
| [PDF](paper/qutrit.pdf) | `bf9237d63ebe4656fccc9859a4077a626219a997556f356358f4fffdfe3263a1` |

## Exact finite calculations

- Graph enumeration gives 1,044 isomorphism classes, 180 eligible classes, four representatives and 508 translate labels. The four line counts after reduction are 7, 13, 15 and 17. The numbers of integer elimination records are 230, 1,949, 514 and 2,711.
- The moment bounds use 162 positive forms in the unrestricted global calculation. The fixed-support certificates reconstruct inequalities on a distinguished pair, triple and complementary four sites. The check on three lost qubits also verifies the direction of rounding in the two recovery bounds.
- The quotient calculations use 877, 872, 334 and 439 moment variables for the four cases requiring integer certificates. The product-unitary support test covers 114,919 coefficient lists. The final order test treats 409 remaining spectra.
- For the cubic relations the mean Gram entries at disjoint, incident and equal pairs are $-6/35$, $9/70$ and $3/7$. The three incident certificates use 50, 253 and 130 positive probes. The logical two-plane certificates use 147 and 63. An independent reconstruction agreed on all five final integer numerators and denominators. Switching the two off-diagonal blocks made both two-plane bounds fail.
- The logical parity certificate has 153 positive tests and 825 equations. In the order used in the paper, the constant is $-10000000001551983952002135137295325749152$ and the sum of the other absolute coefficients is $13226560651764636075627387429700116$. An independent implementation reconstructed all 978 coefficients from the local Pauli matrices. Reversing the off-diagonal blocks lost the contradiction. An independent count over $4^7$ Pauli labels also checked the weight transforms for the Schmidt bounds.
- All 60 three-copy matrices of Section 17 are positive semidefinite, with rank sums 57, 47 and 46. For each of the two functionals in Section 18 the 2,339 integer numerators pass the alternating trace, all 7,890 low-support coefficient equations and all 64 products of weight sums. Each functional passes 918 exact matrix tests. In the order of equation (18.3) the unrestricted rank sums are 2,586, 2,288, 1,197, 2,128, 1,739 and 1,469. The pure rank sums are 2,224, 1,953, 969, 1,874, 1,633 and 1,377. The pure construction also has the prescribed slot zeros and zero shadow sums of weights zero and one. These checks certify truncated functionals. Neither supplies a physical encoder.
- Two independent Pauli actions check the sign examples. The expected full-code failures are `IIIIIIX` and `IXXIIII`. The direct Gaussian-integer checker also accepts a two-column code with no failures. All 26 deliberate corruptions in [negative.py](checks/negative.py) were rejected.

## Independent checks and formal coverage

Separate reviews used fresh contexts to test the mathematical reductions and finite certificates. Among other cross-checks, an independent implementation enumerated all $4^7$ Pauli labels for the split identities. The four-copy review rebuilt the site contractions and used a different basis to check the six matrix families by integer congruences. A randomized evaluation provided an additional consistency check on saved intermediates. The exact replay in the archive computes the tensors directly and does not use that randomized check. These reviews were performed with AI assistance and carry no external peer-review status.

The [Lean acceptance file](lean/Acceptance.lean) checked 54 declarations with axioms confined to `propext`, `Classical.choice` and `Quot.sound`. The formal proofs include the weight-three and weight-four identities and the counts of sets satisfying the stated Pauli mass thresholds. The spectral interpretation and the sharp-measurement argument use the paper proofs. The [coverage table](lean/README.md) identifies the parts of the argument that still depend on paper proofs and finite arithmetic.

## Search controls

The [recorded numerical search](search/observations.json) contains 96 stages. Loading them checked the saved data and skipped every completed optimization. The independent [score calculation](search/inspect_trace.py) recovered total squared defect 1.1042406163 for the saved best columns. This matrix fails the code conditions. No numerical residual or convergence report is used in the finite proofs.
