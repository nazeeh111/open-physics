# A three-line inequality at 0.2214489

[Paper, Sections 5–7](../../transition/main.pdf) · [Replay](verify.py) · [Parameters and digests](parameters.json) · [Recorded comparison](replay.txt) · [Angular test](../../transition/exact.py)

The claim is a strictly positive difference between the two sides of equation (14) in the paper. It uses **total Pauli probability 0.2214489 and exponent 0.00886863** in both experiments. The bound gives a contradiction to zero capacity only in combination with the ordered-moment violation in Section 3.

## Recompute the sign

The full comparison needs Python 3.11 or newer, a C++20 compiler supporting 128-bit integers, an LP64 system with IEEE binary64 arithmetic, and MPFR 4 and GMP with development headers. The data and both source files are included in this repository. Run from this directory.

```sh
python3 -I -B verify.py --inputs-only
python3 -I -B verify.py > strip-run.txt
python3 -I -B ../../transition/certificate.py --replay strip-run.txt
python3 -I -B ../../transition/exact.py
```

The first command only checks the input data, source digests and generated checker. The second compiles and evaluates the entire comparison. Use `CXX` for a different compiler or `MPFR_LIBS` for custom include and library flags. The optional `--work DIR` retains the build in an empty directory. The check takes substantially longer than a checksum or the angular test.

The third command checks the stated bound against the new output and checks that the two parts of the proof use the same parameters. The last command verifies the actual angular inequalities, including the independent fixed-width calculation and a reversed-phase control.

## What is certified

The driver checks three compressed integer arrays against their uncompressed SHA-256 digests and validates their ranges. It reads [compare.cpp](../osman/compare.cpp) and [enclosure.hpp](../osman/enclosure.hpp) from the neighboring directory. It replaces only the two rationals for noise and exponent, then verifies the digest of the generated source. It retains the original automatic pass criterion $4\times10^{-8}$. The paper reports a stronger one-sided inequality, verified separately by [certificate.py](../../transition/certificate.py).

| Data | Entries | Purpose |
| --- | ---: | --- |
| [Profile](profile.txt.gz) | 16,618 | Exponent of the two input signals on a bias grid |
| [Waves](wave.txt.gz) | 335 | Three analytic functions on the strip |
| [Lift](lift.txt.gz) | 131,073 | Nonnegative increments to the right boundary |

Basic arithmetic and square roots use widened binary64 intervals. Transcendental bounds use direct MPFR evaluation with directed rounding. We disable fast math and contraction. The [recorded replay](replay.txt) used MPFR 4.2.2 and covered 131,072 height cells and 1,965,112 contour intervals, including both real tails and the Fourier tail. The common shift was zero. Subdivision counts may change with different proposals. The lower bound from the four rounded table entries alone is $229717101/10^{15}$.

The printed enclosure is for the **computed conservative comparison**. Bounds on the receiver and harmonic costs may have slack. No upper bound on the true capacity is inferred. The calculation uses the proof of the continuous estimates in Section 7 and the stated machine arithmetic assumptions.

## Provenance

The original construction, data and enclosure argument are from [Luqman Osman, pinned revision 334810e](https://github.com/frostlinex/depolarizing-capacity-threshold/tree/334810e18dd136fb2a8a469a902c8b6b2b7b6043). These integer arrays are modified from that starting point. The [license](OSMAN-LICENSE.txt) is included. For the unmodified comparison see the separate [original replay](../osman/README.md). No numerical margin from that replay is reused.

## How the new data were selected

The following searches propose integers. The direct replay reads only the final integers and checks the resulting inequalities from scratch.

1. For receiver knots $y=i/12500$, $|i|\le1400$, estimate $P$ on the original profile with input knots $j=1125,\ldots,9117$. Put $B(y)=(P(y)+P(-y))/2-I(y)$. Raise $P(y)$ by $\max B-B(y)$ and add a small odd piecewise linear function $g(y)$. The odd part redistributes the two contributions to the affinity while preserving their sum. Its values at $y=0,.005,\ldots,.09$, in units of $10^{-8}$, are
   `0, 118, -51, -65, -104, -47, 20, 33, 43, 11, -33, -66, -65, 16, 37, 34, 25, 27, 0`.
   It vanishes beyond this interval on the positive half-line. For the resulting target $P'$, use $\min_y(P'(y)+I_t(x\mid y))$ as the proposed profile at $.154<x<.437$, rounding down in units $10^{-14}$ and limiting the absolute change to $5\cdot10^{-5}$. The profile outside this interval remains unchanged.
2. For the wave search, approximate the interior and left contributions to the harmonic center using the Poisson kernel on the narrower strip $0\le \Re z\le1$. Perturb negative Fourier coefficients using derivatives at the sampled active biases and stationary contour shifts. Project trial changes to preserve the wave values near tight contour constraints. The narrower-strip objective can miss the right-boundary cost. The search therefore also evaluates the right boundary on the full strip. A competing large-bias branch near height $1.75$ made the right boundary expensive. To reduce that cost, the search added a cosine packet to the positive coefficients of $\Lambda$. For $20\le j\le55$, its unrounded amplitude in real units was $-0.0047\,(2/36)\cos(j\pi\,1.75/6)$. The complete integer list fixes every choice.
3. Use the original nonnegative lift as an initial value. At each step add the interior deficit to the current lift in real units and project back onto nonnegative values. Include a local allowance for the residual deficit and curvature, then round up in units $2^{-48}$. These steps can use ordinary floating point because the direct replay constructs fresh rigorous line bounds and verifies the final lift over every height interval.

No optimization success or convergence assumption enters the proof.
