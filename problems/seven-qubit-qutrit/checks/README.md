# Exact checks

Python 3.11 or newer suffices for the mathematical checks. They use the standard library and require no optimizer, internet connection or local package installation. From this directory run

```sh
python3 -I -B run.py
python3 -I -B negative.py
```

The first command calls each proof checker in an isolated subprocess. The four-copy check is the longest. It prints progress after each transform and after every 180 matrices. Select one witness with `--pure` or `--unrestricted`, or check both with `python3 -I -B -u degree8.py`. The graph enumeration, integer matrix calculations and gate enumeration can take time. It requires the two incomplete examples to be rejected when tested as full solutions. The second command deliberately damages in-memory copies of coefficients, orbit data, test vectors, symmetry generators and columns. It requires each indicated failure.

## Checking a proposed encoder

```sh
python3 -I -B candidate.py matrix.json
```

The input is a JSON array of 128 rows. Each row contains three pairs of integers `[real,imaginary]`. Normalize each nonzero column by its own positive Euclidean norm. This format covers Gaussian-integer numerators, including rational real and imaginary parts after clearing denominators separately per column. It imposes no restriction on candidates in the theorems. A different algebraic number field would need corresponding exact arithmetic.

The leftmost printed Pauli acts on bit zero of a row index. The checker rejects zero or nonorthogonal columns, applies each local operator to pairs of rows and tests the 210 compressed matrices by integer cross multiplication. It exits unsuccessfully if any compression fails. Failure matrices are unnormalized numerators. Without an input it tests a complex rephasing and rescaling of a two-column Steane encoder and the two incomplete three-column sign tables.

[one.txt](one.txt) and [two.txt](two.txt) each contain 128 rows of three signs, with normalization by √128 understood. Each fails one test. [one_short.py](one_short.py) uses a second implementation based on the bit masks and phase of the Pauli action. Both commands below are **expected to fail**.

```sh
python3 -I -B one_short.py --require-full one
python3 -I -B one_short.py --require-full two
```

## What each calculation covers

| Check | Inputs | Exact calculation |
| --- | --- | --- |
| [check.py](check.py) | graph.json | Split and total enumerator rows, coverage of 1,044 graph classes and four exterior-square identities |
| [subspace.py](subspace.py) | subspace.json, graph.json | Graph label loops, coverage of all 508 lines, 5,404 records eliminating the possible minors |
| [three.py](three.py) | three.json | Nine rational inequalities from 162 positive forms and the three-copy equations |
| [pair.py](pair.py) | pair.json, triple.json | Bounds on a fixed pair and a fixed triple in the pure case |
| [supports.py](supports.py) | threebody.json, defect3.json, defect4.json | All triples, pure exact four-site supports, higher-weight split identities and the two recovery probability estimates |
| [triangle.py](triangle.py) | triangle.json | Contradiction for simultaneous absence of opposite outcomes on three sites |
| [parity.py](parity.py) | parity.json | Exclusion of a common weight-four Pauli eigenvalue |
| [stabilizers.py](stabilizers.py) | fixed0.json, fixed1.json, fixed2.json, fixed4.json | Six possible pairs of checks, with integer three-copy certificates for four cases. The other two have a rank argument in the paper |
| [product.py](product.py) | Generated supports | Exact affine ranks and deletion of degree-two indicators in the pointwise symmetry calculation |
| [gates.py](gates.py) | Generated spectra | Error-image counts, signed moment minima and repeated-eigenvalue rank restrictions |
| [pure.py](pure.py) | Three embedded probes | Pure weights, strict lower bound and channel action rows |
| [degree6.py](degree6.py) | Four parameters and the pure equations | Rational degree-six functional, all 60 positivity matrices and the spin weights |
| [degree8.py](degree8.py) | moments8.json, pure8.json | For each witness, all 7,890 low-support identities on the sorted words, alternating trace, 64 weight products, raw transpose symmetry and 918 positivity matrices. Also the extra pure zeros and two shadow sums |
| [cubic.py](cubic.py) | Three-copy equations | The three Gram entries for the pair contractions and the two zero norms |
| [spinrank.py](spinrank.py) | spinrank.json | Three-copy sign for the rank bound and three pure thresholds |
| [stars.py](stars.py) | spinall.json, spinfour.json, spinthree.json | The incidence identity and the three strict bounds on the sum of the spin-reversed pair masses |
| [planes.py](planes.py) | plane.json, planepure.json | Positive lower bounds at a given site on all logical two-planes with and without the purity hypothesis |
| [path.py](path.py) | Polynomial identities | Two eliminations for a path and a disjoint edge in the zero graph of the pure cubic relations |
| [forks.py](forks.py) | forks.json | Two paths, with a rank-one state specified by the vectors. Checks the 203 positive tests and 715 equations by bounding the quadratic irrational |
| [foursets.py](foursets.py) | overlap.json, slopes.json | Three pairwise bounds, counts of exceptional sets, a second-moment bound and four inequalities for the spectral variance |
| [permgroup.py](permgroup.py) | Groups generated by prime cycles | Subgroup coverage, class sizes and normal closures |
| [orbit_rank.py](orbit_rank.py) | Matrices of the six- and seven-site actions | Monomial representations and eight full ranks modulo 421 |
| [cyclic.py](cyclic.py) | shift.json and gauge013.json, gauge016.json, gauge123.json | Complete spectral list, basis changes and integer positivity tests for a cyclic shift |
| [five.py](five.py) | five.txt | All 58 order-five spectra, six dimension tests and 48 two-copy certificates |
| [spin5.py](spin5.py) | spin11023.txt, spin12012.txt, spin12014.txt, spin12123.txt | Three-factor certificates covering all four remaining spectra with integer square roots and rigorous error bounds |
| [tomography.py](tomography.py) | readincident.json, readoutside.json | Logical spin estimates and all nine measurement bounds at one specified site |
| [fivepair.py](fivepair.py) | fivepair.json | Plane bound for measurements of weights four and five after two erasures |
| [erasure.py](erasure.py) | erasure.json | Incident upper bound below 3.928458, enough to exclude four weak pairs through a vertex |
| [neighbors.py](neighbors.py) | neighbors.json | A common encoder on the 2 + 5 and 1 + 3 + 3 splits excludes three failures at the marked site when the identity spin pairing vanishes |
| [auxiliary.py](auxiliary.py) | auxiliary.json | Three trace-one states of ranks 2, 1, 1 exclude a three-dimensional missed space under purity |
| [balanced.py](balanced.py) | fourcut.json, fourpure.json, fourthird.json, fourplane.json | Four inequalities for the rank and information on four retained sites |
| [hiding.py](hiding.py) | hiding.json | Conditional bound when all tests touching the erased triple have zero expectation |
| [fourleak.py](fourleak.py), [transmission.py](transmission.py) | fourleak.json, transmission.json | Signal on a chosen logical two-plane for any split into three and four qubits |
| [recovery.py](recovery.py), [recoverypure.py](recoverypure.py) | bellthree.json, bellfour.json, bellthreepure.json, bellfourpure.json | Qutrit signal bounds on both sides of the split |
| [decoder.py](decoder.py) | decoder.json | Exact cancellation on 19 moments of a three-qubit decoder with qutrit output |
| [axisfour.py](axisfour.py) | ax4proof.json | Full-support scalar Pauli exclusion from four copies and 1,814 explicit directions |
| [rowfull.py](rowfull.py) | rowfull.json | Three-copy test excluding any missing string under five-site parity |
| [sixmark.py](sixmark.py) | sixmark.json | Six-site scalar Pauli exclusion from 17,876 directions and 32,879 equations |
| [logical3.py](logical3.py) | logical3.json | Opposite parity on a logical plane and line. Rebuilds the local matrices, signed moments, 825 equations and 153 positive tests |
| [schmidt.py](schmidt.py) | Generated rows | Weight-four identity and the arithmetic for the four rank thresholds |
| [relaxed.py](relaxed.py) | Generated rows | Dimension identity at sizes 3, 4 and 5 |
| [one_short.py](one_short.py) | one.txt, two.txt | Direct compression of both sign tables and their four-column extensions |
| [candidate.py](candidate.py) | Optional JSON | Independent Gaussian-integer matrix checker and controls |

In the paper, the derivations establish which equations and positive forms may be used. The checkers reconstruct them, verify cancellations exactly or retain explicit bounds on the remaining coefficients. A numerical infeasibility report never serves as a certificate. The calculation for a restricted family assumes a common vector or a symmetry only in that family.

For the shift calculation, invoking the script without arguments checks all sixteen spectra. Passing individual three-digit labels selects specific cases, for example `python3 -I -B cyclic.py 013 124`. Each label is printed only when all tests for it succeed. The calculation uses a rational approximation with a proved error bound for seventh roots and exact integer lower bounds for Schur complements.

For a five-cycle run both scripts. With no arguments they check all the applicable spectra. Use the five digits of a label for a selected calculation, for example

~~~sh
python3 -I -B five.py 11002
python3 -I -B spin5.py 12123
~~~

The first two digits describe the rotations at the two fixed sites and the final three describe the logical action. The two-copy data start with a basis table. Every other line gives one spectrum and its witness in the format of the paper. Each three-factor file begins with its label and gives one lower triangle per line. The three-factor script reconstructs the spin bases, constraints and product rearrangement. It checks both sets of strict inequalities and requires the specified totals independently for each label.

For the seven-site scalar test, `python3 -I -B -u axisfour.py` prints the logical ranks, orbit and equation counts, and signed remainder. For six sites the corresponding command is `python3 -I -B -u sixmark.py`. Both tests require all three codewords to have common parity on the indicated sites in some product basis. When exactly five factors act, `rowfull.py` uses the hypothesis of a missing string after local alignment. The code may have no such parity. The split measurement tests use the three-copy contractions from the spin bounds. The ordinary and pure four-site certificates have different hypotheses, checked against their file labels before accepting a bound.

The recovery tests distinguish two logically separate assumptions. The code tests use the rank-three parent even when the input is a qubit in a selected plane. The independent decoder inequality uses a positive contraction with prescribed partial trace. Its rational data give 17 matrix directions and one spectral inequality. Only the constant survives.

## Source archive and PDF

```sh
python3 -I -B paper.py --replay
python3 -I -B paper.py --match
```

These commands additionally need pdfLaTeX, AMS packages, Latin Modern, microtype and hyperref. The first checks archive membership and contents, builds the extracted sources with shell escape disabled and runs the bundled mathematical checks. The second also requires identical PDF bytes and thus a matching TeX environment. To deliberately regenerate both files use `paper.py --write --replay`. The archive includes the manuscript and the mathematical verification suite in `anc/`. The packaging script, development mutation tests, Lean sources and numerical search stay in the repository.
