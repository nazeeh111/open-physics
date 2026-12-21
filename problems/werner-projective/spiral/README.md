# An eleven-block Bell matrix on two spiral grids

Run `python3 -ESBu verify.py` from this directory, or from `anc/` in the source archive. It uses Python 3.11 or newer and a little-endian C++20 toolchain with signed 128-bit integers. Set `CXX` to the compiler executable if needed. No third-party Python package, solver, network or random search is used. The replay creates temporary files under the system temporary directory. Allow 1 GiB of free space. Progress on standard error during the strip calculations is normal.

- `python3 -ESBu verify.py --path direct` runs the complex Fourier calculation, raises solid harmonics by degree and uses integer elimination.
- `python3 -ESBu verify.py --path other` uses centered phases, an associated Legendre recurrence, separate Gram factorizations, eight-row sums and rational row reduction.
- `python3 -ESBu verify.py --standalone` runs both computations without the estimate that uses the earlier dyadic search.
- `python3 -ESBu verify.py --entry 0 1` reconstructs one zero-indexed integer coefficient. For its unit vectors divide each displayed triple by its indicated length. The query skips the proof checks.

## What is certified

The integer matrix is the one of [Pokutta, sections 15.3 and 15.4](https://lemmata.iol.berlin/grothendieck-lower-bounds/). The [upstream archive](https://github.com/ZIB-IOL/lemmata/blob/b44b8f3a5aba458a114655fc99d8528e7c15720c/docs/grothendieck-lower-bounds/rotation-residual/eleven-degrees.zip) at b44b8f3 has SHA-256 `876812d2a776e43663ae1de1939abda1f4f2c9830c2160d844e05835f899e394`. Both paths regenerate the published feature digests using the rational spiral description and 139 integer corrections. The original ball vectors give the reported rational score. The normalized first three feature coordinates give the unit score.

| Claim | Result |
|---|---|
| Attained sign score | 17950847275605121507560570 |
| Upper bound on the classical maximum, using the singular transform | 18874477951918691844096000 |
| Upper bound using the cited dyadic result | 18014270506371935024814489 |
| Ratio for the fixed matrix in arbitrary dimension | Below 1.445097841 |
| Ratio for arbitrary coefficients and arbitrary three-dimensional vectors | Below 1.4451034 |

The sharper classical upper bound uses the [continuous sign estimate](https://github.com/nazeeh111/open-physics/blob/14aa67b39062849da96d174f1f54276fabdc7624/problems/werner-projective/paper/gain.pdf). That estimate relies on [Pokutta's dyadic search theorem](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/). The two programs check the new argument from this input. They do not rerun the earlier exhaustive search. The alternative bound uses the analytic inequality of [Singh](https://hexagonmath.org/2612.01714v3), proved in the paper in the form needed here. Both classical upper bounds cover all assignments on the full grids.

## Inputs

- `coordinates.json` stores the eleven block coefficients and the signed unit changes that recover the published coordinates from the ideal spiral.
- `signs.bin` stores 433 sign pairs, first the left side then the right, with 49,152 bits each. Read the most significant bit first. A one encodes minus one. The first record attains the sign score.
- `bases.json` selects eleven rows at a time for 189 linear systems. The targets and scales are given in the simultaneous sign tests section.
- `polygons.json` gives the polynomial filter, the seven polygon rows, the base and offset numerators, and the axis integers of the cited continuous estimate.
- `singular.json` gives the five polygon rows and four latitudes used in the alternative comparison.

The harmonic bounds, sign prices and Fourier interpolation allowances are proved in the accompanying LaTeX manuscript. Printed decimal diagnostics in the programs are for inspection. Integer and rational comparisons determine acceptance. Neither this particular matrix nor this restricted family settles locality at 173/250.
