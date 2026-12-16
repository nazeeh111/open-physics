# Reproducing the spherical sign bounds

Use Python 3.12 with its standard library, a C++20 compiler with signed 128-bit integers, and a little-endian machine with 32-bit `int` and 64-bit `long long`. Use `CXX` to select a compiler executable if needed. The default is `c++`. Keep assertions enabled. The programs build temporary executables, so use a writable temporary directory where running a binary is allowed. No optimization package, random seed, downloaded table or network access is needed for the new computations.

From this directory run

```sh
python3 check.py --test-only
python3 verify.py
```

The first command tests a few analytically known inputs and the filter. It does not prove the numerical bound. The second checks the ten JSON file hashes in `SHA256SUMS` and runs both evaluations of each result. It stops on failure. Allow for a long computation, especially for the two degree-4095 moment tables. The verifiers use integers, rational numbers and analytic error bounds. They do not rerun the search that produced the input data.

Use `python3 verify.py --only sphere` for the unrestricted local bound. Use `--primary` to omit the second implementations. Repeat `--only` to combine sections.

| Section | Main computation | Second computation | Scope |
|---|---|---|---|
| `sphere` | `check.py`, `moments.cpp` | `orders.py`, `orders.cpp`, `square.py` | 72 weighted pairs on the whole sphere, through degree 4095 |
| `degree9` | `degree9.py` | `cartesian.py` | Odd degree-nine kernels, continuous and specified positive rules |
| `windows` | `windows.py` | `rodrigues.py` | Five exclusions for missing ranges of absolute overlaps |
| `overlaps` | `overlaps.py`, `overlaps.cpp` | `cones.py`, `cones.cpp` | Up to five nonzero absolute overlaps, including arbitrarily close values. Runs `windows` first |
| `templates` | `templates.py`, `grid.cpp` | `meridian.py`, `integral.cpp` | Degree-eleven test for 328 prescribed responses against an unrestricted party |
| `rotations` | `rotations.py` | `orthogonal.py` | Symmetry restrictions for the degree-eleven and cubic tests |
| `settings` | `settings.py`, `products.cpp` | `zonotope.py`, `vector_squares.cpp` | Five or six directions on one side, with arbitrary opposite menu and vector dimension |
| `axes` | `axes.py`, `witness.py --test` | `potential.py` | Angular refinement using Pokutta's small-moment and cap estimates |
| `cells` | `cells.py` | `rings.py` | Finite integer witnesses at 20,000 and 77,500 settings per side. Runs `axes` first |
| `matrices` | `matrices.py` | `prices.py` | IBB vector bounds and attained sign scores for two integer matrices |

For the first section the driver compares every cross product after reconciling the two scales. To retain the intermediate tables use fresh paths.

```sh
python3 check.py --table forward.json.out
python3 orders.py --compare forward.json.out --table reverse.json.out
```

The first visibility bound should exceed 0.691985193865, including a charge for rounding. The comparison over 147,456 entries uses the largest sum of absolute differences within a pair. Neither enclosures nor scores printed in decimal are reused as inputs. The shared data for the two computations are the profile parameters, heights and weights.

## Finite witnesses

The formulas in the paper define matrices without storing billions of entries. To inspect individual entries and their corresponding directions, use zero-based indices. For example,

```sh
python3 cells.py --size 77500 3 4000
python3 cells.py --size 20000 19999 0
python3 witness.py --order 680 0 462399
python3 witness.py --order 340 0 115599
```

The first two commands also give a deterministic integer choice at scale 10^20. The proof allows an error of one integer unit per entry, including in the sign bound. The latter two are the separate positive quadrature construction with real coefficients. The global sign bounds follow by integration and the cited cap estimate. Inspecting entries alone cannot prove them. No witness here certifies nonlocality at 173/250.

## Sources and optional comparisons

The `precursors.json` data recode the 92 profile pairs of [Marseille Team Maths](https://doi.org/10.5281/zenodo.25087810) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The heights are rescaled to the integer representation in the paper. New profiles were fitted and modified from this starting point. The kernel in `axes.json` uses [Sebastian Pokutta's dyadic rotations](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/). The larger classical search is a cited input, outside the new checks. The integer data and supplied row signs in `matrices.json` come from the [IBB examples of Márton et al.](https://github.com/istvanmarton/IBB/tree/2da2732ac90cfa9eb52eeaff92b349fedb9d3daa/Examples). Only attained sign values are required in the file comparisons.

To audit earlier computations, obtain the [latitude](https://raw.githubusercontent.com/ZIB-IOL/lemmata/b44b8f3a5aba458a114655fc99d8528e7c15720c/docs/grothendieck-lower-bounds/certificate-k3-latitudes/verification.zip) and [dyadic](https://raw.githubusercontent.com/ZIB-IOL/lemmata/b44b8f3a5aba458a114655fc99d8528e7c15720c/docs/grothendieck-lower-bounds/certificate-k3-dyadic/verification.zip) archives separately. Then run

```sh
python3 previous.py latitudes.zip dyadic.zip
```

This verifies pinned hashes, compares earlier profiles and scalar inequalities, enumerates the small polygon problems with `circles.py` and `words.cpp`, and bounds the meridional discretization with `meridian_rows.py`. It reads data without executing upstream code. It does not enumerate the large dyadic search trees. The paper states which results depend on these trees. More detail is in [the audit record](https://github.com/nazeeh111/open-physics/blob/main/problems/werner-projective/PRIOR.md).
