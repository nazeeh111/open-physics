# Checking the sectoral and cubic sign norms

Run the two complete proofs from this directory or the `anc` directory in the source archive.

```sh
python3 -ESBu verify.py
```

Use Python 3.10 or newer with the standard library and a C++20 compiler supporting signed 128-bit integers and `-ftrapv`. Set `CXX` to the compiler path to override `c++`. The driver checks the manifest and pins all eight JSON inputs, builds in a temporary directory, and uses no optimizer, network or external numerical package. Allow several minutes or longer on a busy computer. Exit zero and the final message that both replays passed are required. Use `-v` for per-frequency progress.

The paper proves sharp bounds for modified kernels relative to any pole. It also gives the unrestricted sign norm of the cubic family through coefficient 7/10. At visibility 173/250 it gives a necessary condition for locality. It leaves the general Bell-locality question open.

## What is verified

* `--only first` and `--only second` run the two arithmetic paths separately. They share the stated inequalities, exact scalar checks and input data. They use different enclosures and certificates for the large comparisons. The program prints some decimal diagnostics. All decisions use integers or rational bounds.
* `--only constants` checks the files, theorem parameters, radial quadratic forms, elementary inequalities and probabilities. These checks also run on every other invocation.
* `--only polygons` checks all word maxima and the infinite spectral tail. The data in `polygons.json` are the thirteen rows from the degree-eleven symmetry calculation. The eight rows in `octet.json` give the cubic bound. Both use integer units of 10 to the power minus eight, including the constant offset and the slope. The check pairs `words.cpp` with `small.py` and `cycles.cpp` with `spectral.py`. The first uses the Legendre recurrence through 3585, the second Laurent coefficients through 4095. Both then use a decreasing energy.
* `--only branch` covers all 25 rectangles in `strips.json` and encloses the endpoint value strictly between 0.72411632061836 and 0.72411632061845. Horizontal and vertical endpoints have denominators one million and ten million respectively. The module `mixture.py` also encloses the exact minimum probability of simultaneous third-moment opposition when only the first and third traces are prescribed. Both computations place the minimum strictly between 0.367892968077 and 0.367892968079. A vanishing fifth trace rules out equality. In `three.py` a four-pair law that matches all three traces has probability between 0.39583830 and 0.39583832. The first calculation uses binomial moments and a rational inverse. The second uses Laurent coefficients, elementary primitives and determinants. The two integrations use dyadic angle bisection and a binomial primitive in `curve.py`, then rotated nodes and an arcsine primitive in `roots.py`.
* `--only meridians` checks 480 closed height strips including both endpoints. The first program `waves.cpp` verifies source saturation on a distance mesh of denominator 256. The second, `redistribute.cpp`, verifies an allocation directly on a different mesh of denominator 250. Both bound entire cells, including a price that can vanish.
* `--only matrices` tests each of the five comparison tables. The primary calculation in `geometry.py` and `forward.py` uses polynomial expansion, arctangents, Taylor series and lower bounds on Schur complements. The independent calculation in `backward.py` uses the Legendre recursion, homogeneous coefficients, beta integrals, isolation of a Chebyshev zero, and integer Gram factors with strictly diagonally dominant residuals. Each path proves 86 matrices of order 21 and 456 of order 46.

## Table format

Each of `degree3.json`, `balance40.json`, `balance100.json`, `erase40.json`, `erase100.json` specifies its chart, tilt, two sectoral coefficients, taper, radial lower bound, fraction of the cost used in the row comparison, and Legendre coefficients of the affine correction. Decimal strings are rational. The field `degree` gives the Bernstein degree, twice the spherical degree. The `blocks` array contains a single base64 string split into lines. Join, decode, decompress with gzip and check the inner SHA-256. The payload consists of little-endian signed 64-bit integers divided by 10 to the tenth power. In order from slowest to fastest, the indices are initial vertical control, party change (0 or 1), nonnegative angular lag through half the period, and final vertical control. Reflect other lags. The row tests use these oriented entries. The spectral tests use their symmetric part.

The polygon construction follows [Sebastian Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/). The new meridian proof extends the [earlier cubic computation](https://github.com/nazeeh111/open-physics/tree/2926a5ef5d539238ce7ae56885f63ac3645fea79/problems/werner-projective/cubic). See `sectoral.tex` in the archive for the analytic reduction, sources and limits.
