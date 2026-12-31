# Graded meshes and logarithmic rounding for balanced polynomial factorization

The article gives a geometric upper bound for a balanced split on an interval. Its input polynomial can have complex zeros. The principal hypothesis is a supply of roots whose locations and local scales allow changes of signed multiplicity. A separate pressure criterion needs no mesh as input. Neither criterion gives a sharp unconditional exponent for all complex lists.

[Read the paper](graded.pdf) · [Download the LaTeX source and checks](arxiv/graded.tar.gz)

## Finding the statements

| Question | Reading guide |
| --- | --- |
| What does the mesh need to cover? | Section 1 states the local clearance bound. Section 7 permits a population in place of repeated roots. |
| What if I am allowed to change the polynomial? | Section 2 constructs an adaptive mesh based on the angular covering number. Section 11 gives an exact example of a large change in the normalized response. |
| Where is nearby support needed? | Sections 3–6 prove the rounding theorem and identify the gaps at which an even transfer is useful. |
| Can different regions provide different scales? | Sections 8–9 use the energy comparison and combine accessible intervals. |
| What if only the original product is known? | Section 10 gives a test using variations of positive semicircle averages. |

A grading condition permits the radii to vary over powers of the degree. Only adjacent radii and their separating distance have to stay comparable, up to fixed factors. In the local version, an interclass gap with integral cumulative target and the appropriate parity can be left inactive in the initial rounding.

The proofs use real coefficients as an intermediate device. The output of the existence proof uses actual root occurrences. No part of the asymptotic proof is claimed to be formalized in Lean. The bounded-observation statement pertains to separate normalizations in the direct quantum experiment. It gives no general computational lower bound.

## Exact checks

Python 3.10 or newer is sufficient. No third-party packages are required. Run these commands from the directory containing this README, using either the project version or the extracted ancillary directory.

```sh
python3 -B software/check.py
python3 -B software/test_mesh.py
python3 -B software/mesh.py verify software/twopeaks.json software/twopeaks.mesh.json
```

The checks use rational inequalities. Floating-point logarithms in the table produced by `check.py` only display bounds that were compared as rational products. Do not run the diagnostic scripts with Python optimization enabled, since that disables their assertions. The command-line geometry verifier uses explicit exceptions.

* The 64-step geometric example has constant-prefix error at least 64 in binary logarithms. The alternating choice has an upper bound below 21 throughout the complex plane. The program verifies these bounds without a sampling grid.
* The Cantor tilings have 23, 241, 2027 and 16357 cells at depths 3, 6, 9 and 12. The program checks the exact widths, total length, grading and number of terminal intervals.
* The min-kernel identity is tested on 3000 schedules. Another 2000 checks use centered measures with nonreal support in the two-receiver inequality.
* The two-peak certificate adds 54 locations with eight occurrences each. It raises the degree from 60000 to 60432. The exact ratio of squared values at the right and left endpoints is between 2^390 and 2^391. The normalized squared response changes by more than 1 − 2^(−390) although both polynomials split at cost one. Seven malformed certificates are rejected.

The transfer checks concern finite cases of the proof. They do not verify all inputs to the asymptotic theorem, and the numerical count of examples carries no statistical interpretation.

## Constructing and verifying a rational mesh

```sh
python3 -B software/mesh.py make software/twopeaks.json new.mesh.json
python3 -B software/mesh.py verify software/twopeaks.json new.mesh.json
```

Use a new output filename. The input format is illustrated below.

```json
{"projections":[["1/3",40000],["-3/5",20000]],"h":"1/16"}
```

Each row contains the real part of a root and a positive integer multiplicity. Imaginary parts play no role in selecting the centers. The constructor clamps the horizontal coordinates to the closed interval. The degree is the sum of multiplicities. Supply `h` between its reciprocal and one, inclusive. Use integers or rational strings for all coordinates and widths.

The output lists exact pairs of real and imaginary coordinates of the added roots, with a common even multiplicity. The program uses a rational upper enclosure for each square root, checked by squaring. It finds the minimum of the resulting piecewise-linear functions by predecessor and successor searches. The verifier independently checks each leaf against the full list of projected points, checks its parent, and confirms the tiling and local width bounds. Its direct checks trade speed for transparency on large lists.

The certificate applies to the mesh geometry. The program does not alter the input polynomial file or calculate a balanced factorization. Multiplying by the reported linear factors changes the polynomial. Even a small relative increase in degree can cause large normalized response bias. No bias bound for a general modified input is implied.

## Rebuilding

The source archive places the LaTeX files at the top level and the checks under `anc/`. Compile `graded.tex` with pdfLaTeX three times. All figures are drawn in TikZ. In the repository the following commands create and verify the deterministic archive.

```sh
python3 -B build.py --write
python3 -B build.py --match
```

The build compares clean compilations from the extracted source and the listed TeX files, checks the archive contents and rejects missing characters, unresolved references, box diagnostics and LaTeX warnings. Byte equality assumes the same TeX installation and fonts.
