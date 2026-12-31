# Independent interval replay of the many-repetition margin

This checks the finite numerical inequalities in [Luqman Osman's construction](https://github.com/frostlinex/depolarizing-capacity-threshold/tree/334810e18dd136fb2a8a469a902c8b6b2b7b6043). It does not formally prove the limiting coding argument. The lower endpoint refers to a total error probability of 0.221448132226962043. The distinct rational 0.221448135 is used inside the receiver postprocessing argument. The proposed superactivation test at 0.24365 is well above both.

## Reproduce

Use Python 3.10 or newer, Git, a C++20 compiler and MPFR 4 with its development headers and GMP. The script reads a separate, unmodified source checkout. Set `CXX` to the path of a different compiler if necessary. Run from this directory.

```sh
git clone https://github.com/frostlinex/depolarizing-capacity-threshold.git threshold
git -C threshold checkout --detach 334810e18dd136fb2a8a469a902c8b6b2b7b6043
python3 -B replay.py threshold
```

The [driver](replay.py) checks the commit, the exact manifest digest and its 19 files. It checks the bounds and counts of the three data arrays, reruns the upstream rational seed and compares it to [seed.txt](seed.txt). It compiles [compare.cpp](compare.cpp), runs on all 131,072 cells and rechecks the input files. A prebuilt executable can be supplied with `--binary`. The switch `--inputs-only` checks just the inputs.

For a small development run, the standalone executable accepts the certificate directory, a decompressed copy of `lift.txt.gz`, and a positive height prefix as its third argument. The final inequality is checked only at the full height count. There is no prefix shortcut in the driver.

## How the calculation is enclosed

The upstream [written enclosure argument](https://github.com/frostlinex/depolarizing-capacity-threshold/blob/334810e18dd136fb2a8a469a902c8b6b2b7b6043/proof/06_enclosure.md) supplies the analytic formulas. The C++ implementation adapts this algorithm and parts of its [MIT-licensed reference implementation](https://github.com/frostlinex/depolarizing-capacity-threshold/blob/334810e18dd136fb2a8a469a902c8b6b2b7b6043/certificate/booster.py). See [the license](OSMAN-LICENSE.txt). No outside service participates in the numerical proof.

- [enclosure.hpp](enclosure.hpp) represents intervals by finite IEEE binary64 endpoints. It pads each basic arithmetic operation outward, uses nearest-even mode, disables contraction and fast math, and checks the elementary environment assumptions. Transcendental functions are evaluated with directed rounding in MPFR at 96 bits and converted outward to double. Sine and cosine use the Lipschitz constant one. A complex number is a rectangle.
- The tilt search and the complex Newton iteration propose points only. The final inequalities use the enclosures, including all stationary-point residuals. Splitting a tree in a different order cannot bypass the upper-bound comparisons.
- The implementation uses a table of roots of unity for all harmonics and its own radix-two interval transform. It factors exponential ratios in the strip kernel to avoid overflow. The cosine series tail and the interpolation curvature are charged before the final sign test.
- The local run used MPFR 4.2.2 from the installed runtime, a small ABI declaration file for the local LP64 library, and Clang. The portable version includes the system MPFR header. The upstream Python-FLINT binary was unavailable here. The second pass tightened the accepted margin and profile constraints to match the upstream verifier.

[Recorded output](replay.txt) gives a positive interval for the final three-line comparison. The different count of certified contour intervals from the reference checker reflects the adaptive choice of shifts and upper bounds. An input checksum or the text of a successful run alone is insufficient evidence. The driver reruns the arithmetic.
