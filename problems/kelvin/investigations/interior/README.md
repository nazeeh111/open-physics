# Recovering a junction in the corrected coordinate

[Eight-page proof](interior.pdf) · [AMS source](interior.tex) · [Direct calculation](chord.txt)

An edge of a foam can be formed by intersecting two sheets and then moving the intersection so a third sheet can join it. The coordinate before the move need not equal the coordinate afterwards. Here the parameter on the free edge is the projected position along the chord **after** the correction. The shared curve determines the missing derivative data. In the two mirror families we use the assigned affine parameters.

The calculation recovers all 128 signed coefficient bounds on 772 regular panels under the assumptions of the paper. In particular it supplies the 73 ranges for the [triangle reconstruction](../rebuild/README.md) in the new coordinate. The speed columns in the original coordinate are checked separately in the [original edge argument](../robin/README.md).

The assumptions include a regular joined reference with the stated incidence, raw graph descriptions and derivative bounds. The weighted second-derivative bound is needed also on the straight symmetry edge. With a nearby constant-mean-curvature solution and the stated displacement control, the maximum principle extends the slope bounds to the interiors. Existence of such a solution and the remaining scalar, regularity and stability inputs have not been independently established by this calculation.

## Replay

From the Kelvin project root use Python 3.11 or newer and a C++17 compiler named `c++` with signed 128-bit integers. Keep assertions enabled.

```sh
python3 -B investigations/interior/chord.py
```

The [driver](chord.py) uses the pinned coefficient sources and input stream from the [Robin calculation](../robin/README.md), then removes the speed columns. The [derivative routines](gradient.hpp) and [interval check](chord.cpp) reconstruct the branches and test all three families. Add `--trace` for panel diagnostics on standard error, or `--family 48` to isolate the free junction. The small separation of the sheets reported at samples is a diagnostic. The interval proof uses different bounds between the samples.
