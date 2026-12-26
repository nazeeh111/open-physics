# Replaying the support bounds

The calculation uses Python 3.11 or newer, the standard library and a C++17 compiler with signed 128-bit integers and checked arithmetic. Set `CXX` to the compiler executable if `c++` is unavailable. Run from this directory.

```sh
python3 -IB run.py --direct
python3 -IB negative.py
```

The first command builds in a temporary directory, constructs all the lists and checks the inequalities and row spans. The independent pass with `--direct` uses a signed Pauli basis, a different pivot order and a polynomial row-span test for the last ratio. It is optional. A separate verification of the unsaturated pure case is available in the source archive and the repository. Run from this same directory.

```sh
c++ -O3 -ftrapv -std=c++17 ../audit/columns.cpp -o columns
./columns
```

It enumerates whole columns on labeled row positions, enforces the row order at ties, and chooses a representative only at the four-column stage. The remaining three columns retain their labels. The numbers of distinct full arrays reaching the transition test are 1,680, 0, 48 and 36. All four survivor counts must be zero. Compile with assertions enabled.

The command `python3 -IB negative.py` checks the two Steane columns on the identity and all 210 Paulis and rejects 15 corrupted inputs. None of the tests needs an optimizer, a network connection or precomputed lists of supports.

## General case

* `enumerate.cpp` starts with the two four-string configurations in the article. It bounds the reciprocal minima for the two kernels and enumerates one branch specified by the support size, the size of a largest parity class and the type of the quadruple.
* `reduce.cpp` verifies a Cauchy–Schwarz bound with integer vectors and identifies supports under bit flips and permutations.
* `rows.py` performs the linear tests. A chart is the list of points outside the eight-element affine basis. It is used only in zero equations. After that step, diagonal comparisons use the original probabilities.
* `steps.json` supplies short choices that speed up the finite checks. Each key for a support is the sorted list of decimal masks joined with commas. The `plans` table selects charts in sequence. Otherwise the checker starts with the lexicographically first affine basis and tries further bases when needed.
* The `strict` table gives the directions in each separating sum. A direction has the form `[coordinate, charts, coefficients]`. The coordinate can be null. Otherwise a logical vector is chosen to vanish there. The 29 coefficients are indexed first by the empty set, then by the bits 0 through 6, then by pairs of bit positions in lexicographic order. The least significant bit is numbered zero.
* The `last` array consists of two triples `[scale, target, directions]`. Each direction has nonpositive values on the reduced set for that direction. On the original ten strings the sum of the coefficient functions dominates the scaled target. This proves that the target has nonpositive expectation. The last argument of the paper uses both resulting inequalities.
* `../audit/direct.py` reconstructs all 211 signed shifts and checks the same implications without using the primary elimination code.

## Pure case

The column enumeration in `pure.cpp` concerns supports of sizes 12 through 15 with no probability equal to one eighth. It tests necessary linear conditions on all projections to prefixes of four or more columns, then checks both kinds of transitions. The program never assumes equal nonzero amplitudes. The separate enumeration of 120 designs in `run.py` treats a saturated probability at size 15.

The paper supplies the analytical reductions and gives the results used from earlier work. These are conditional obstructions for individual words. They leave open whether a three-dimensional code exists.

## Rebuilding the manuscript

In the repository, `python3 -IB bundle.py --match` extracts all source members and builds the PDF with pdfLaTeX. Byte matching requires a matching TeX installation. Use `python3 -IB bundle.py` to check the archive and compilation without requiring identical PDF bytes. The flag `--replay` also runs the bundled mathematics and controls. The flag `--direct` adds the signed Pauli replay. The independently usable source archive carries the checker directory under `anc/checks` and the additional implementations under `anc/audit`.
