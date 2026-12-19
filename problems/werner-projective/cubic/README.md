# Replaying the odd cubic kernel calculation

From this directory, or from `anc` in the source archive, run

```sh
python3 -B verify.py
```

The full replay uses Python 3.10 or newer, its standard library, and a C++20 compiler with signed 128-bit integers and `-ftrapv`. The default compiler is `c++`. Set `CXX` to a compiler path if needed. There is no download, optimizer, third-party numerical library or external sign search. Exit zero from the full command is required. The driver checks `SHA256SUMS` and builds the first graph calculation in a temporary directory.

The paper determines the best vector-to-sign ratio for continuous odd polynomials of degree at most three on the two-sphere. The ratio lies strictly between 1.4288971157891 and 1.4288971157893. The finite corollary applies to coefficient matrices obtained from positive spherical rules of even strengths at least 6 and 32, in either order. The third angular moment bound gives a necessary condition on a local model, including on a grid of 1,024 axes per party. None of these conclusions decides the unrestricted Werner problem at 173/250.

## Two computations

| Selection | What runs |
| --- | --- |
| `--only first` | Dyadic quadrature, power-series integral, Bernstein polynomial test and the C++ meridian check |
| `--only second` | Shifted quadrature, direct height equation, trigonometric polynomial test and the Python meridian check |
| `--only parameters` | Both branch and finite polynomial calculations, omitting both meridian proofs |
| `--only meridians` | Both mesh calculations, including the third angular moment grids. Omits Fourier matrix, field, branch and finite polynomial checks |

The first and second selections separately cover all required inequalities. The default runs both and compares the enclosures and exact polynomial integrals. The selections are useful for diagnosis.

- `data.json` contains the rational endpoints and integer coefficients printed in the paper. The program proves the root bracket by evaluating its two sides. The checker does not take the proposed decimal bounds as estimates of integration error.
- `branch.py` uses cosine half angles and the cubic in the tangent of latitude. `latitude.py` obtains its angles from Machin's identity, solves the squared equation in height and uses the arcsine series. Both include the full quadrature error from the proof. Every comparison is by integers or rational fractions.
- `meridian.cpp` subdivides the boundary-height interval into 120 closed strips, forms cubic Bernstein bounds and constructs a saturating flow. It checks conservation and capacities. `remesh.py` uses 96 strips, a second vertical partition, polynomial extrema and an allocation of every pair of interaction terms to its two endpoints. It verifies all the allocations. The additional angular inequality uses 160 vertical cells in the first check and 80 in the second. The common reduction in the paper works on arbitrary measurable densities and includes the cells that touch a zero of the price. No interpolation assumption about the signs enters either computation.
- `identities.py` checks the two-dimensional quadratic forms, elementary scalar comparisons and transition constants. It tests the finite polynomial using two bases. The zonal sign score lower bound is exactly `1907625136775833/2750543864640000` in both calculations. The filter has first multiplier `90/91`.

The kernel normalization and a proof of the connection to Bell locality are in the manuscript (cubic.tex in the source archive). The finite comparison uses the positive filter method of [Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/) and a quadratic taper. The analysis of the cubic transition builds on [Bene and Vértesi](https://arxiv.org/abs/2609.35399) and [Marseille Team Maths](https://hexagonmath.org/2612.01243v2).
