# Checking the restriction on individual rotations

Run this command from the repository folder containing this file or from the extracted `anc/` folder.

```sh
python3 -B verify.py
```

Use Python 3.10 or later with its standard library and a C++20 compiler with signed 128-bit integers and overflow trapping. The default is `c++`. Set `CXX` to the path of a compiler to override it. The driver runs offline, builds in a temporary directory and works without a numerical optimizer. Successful completion of every component is required for a full replay. Longer checks print one meridian bound for each record. The printed values are ceilings, and the actual comparisons use integers or exact fractions.

| Option | What the calculation covers |
| --- | --- |
| `--only other` | Exact finite transfer and probability margins, then both proofs for a half-turn and odd orders at least seven |
| `--only small` | Two enumerations of the regular polygons, two Legendre comparisons and the infinite tails |
| `--only primary` | Laurent powers for the reference harmonics, rational positive-definiteness checks, interpolation with interval endpoints, angular averages of graph bounds and a cover by chains of overlapping ellipses |
| `--only secondary` | Roots-of-unity quadrature for the reference harmonics, integer determinant tests, a second mesh with center-radius arithmetic, admissible transfers on the graphs and an independent cover by rectangles |

The two-dimensional cover and the meridian comparisons are complementary. Passing the cover alone establishes no bound on an arbitrary response. The driver fails if a meridian average exceeds its allotted loss. The first method counts a shared longitude endpoint once for each of the two intervals using its value.

## Inputs

* `rotor.json` contains thirteen sets of four symmetric matrices and 87 reference records. Orders three and five use 56 and 31 records respectively. Upper triangles are stored in row order. The matrix entries, angle coefficients `h` and four scalar prices `g0`, `beta`, `g` and `gamma` have denominator $10^{12}$. The allowance `pay` has denominator $10^{10}$. The record also identifies the rotation order `s`, the zero-based matrix set and two mesh parameters.
* `polygons.json` contains the regular polygons and revised integer weights. The offset and weights have denominator $10^8$. The slope is applied only to the positive degree-one channel. The lag pattern and initial weights come from Sebastian Pokutta’s [dyadic rotation proof](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/) and [archive at b44b8f3](https://github.com/ZIB-IOL/lemmata/blob/b44b8f3a5aba458a114655fc99d8528e7c15720c/docs/grothendieck-lower-bounds/certificate-k3-dyadic/verification.zip). Neither word enumeration uses the result of the larger search.
* `rotations.json` gives the earlier piecewise height weights from [Spherical sign tests and the two-qubit Werner threshold](https://github.com/nazeeh111/open-physics/blob/43168a10c7d58076d553fbf84886af7dbc64f697/problems/werner-projective/paper/werner.pdf). The kernel, the half-angle routines and the two checks of the other orders are from that work.

## Interpretation

The bound $0.691999$ assumes that the projection of at least one response onto the odd degrees through eleven has a nonidentity rotation fixing it. The axis and party may vary with the hidden variable. For the finite version, test the weighted harmonic moments in the theorem. It is possible for a law of asymmetric individual responses to be rotation invariant.

The matrix in the paper is specified algebraically on $2^{22}$ axes per party. The filter yields the exact coordinate score, and the restricted margin exceeds $10^{-8}$. The checker uses the identities without materializing the matrix. There is no bound here below $173/250$ for both responses unrestricted. The single-copy Werner question at that visibility is still open in this analysis.
