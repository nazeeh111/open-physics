# First moments of maximizing signs

This directory is the standalone numerical certificate for *First moments of maximizing signs for a spherical Bell functional*. It concerns the six specified multipliers in degrees one through eleven. The open interval $0.004<s<0.1$ remains to be checked for a maximizer that could attain $173/250$. Here $s=1/2-\|\Pi_1((f+g)/2)\|_2/\sqrt3$ after orienting the score to be positive. Neither the unrestricted sign maximum nor the projective Werner threshold is determined.

## Replay

Use Python 3.11 or later with its standard library and a C++20 compiler. In this directory, or in the extracted archive's `anc` directory, run

```sh
python3 -ESB verify.py
```

The default run checks all three input digests, both polygon calculations, both calculations near the hemisphere and the two interval proofs. `CXX` can name the C++ compiler. The two small polygon executables are built in a temporary directory. No network, saved moment table, third-party Python module, optimization package or precompiled binary is needed. The code uses integers, rational numbers and explicit error enclosures. Runtime depends on available CPU time.

For diagnosis, `--part` accepts `inputs`, `polygons`, `near` and `intervals`. Each of the last three parts can also take `--path first` or `--path second`. These options run subsets of the verification. The full run additionally compares the two sets of mean matrices. The mathematical reductions and the derivation of every error allowance are in the accompanying paper.

## What is checked

| Data | First calculation | Second calculation |
|---|---|---|
| `near.json` | `equator.py`, `graph.py` and `secant.py` use a Cartesian expansion, phase coefficients, division of antisymmetric polynomials and integer Schur tests. | `meridian.py` and `deviation.py` use the Legendre addition formula, two phase evaluations, direct graph integrals, interpolation and integer factorization. |
| `laws.json` | `geometry.py`, `moments.py`, `spectral.py` and `segments.py` use a spline recurrence, rational integrals, quadratic root enclosures, a cosine series and Schur elimination. | `alternate.py`, `envelope.py` and `reverse.py` use local polynomials, positive series for the densities, dyadic subdivision, a Chebyshev root and explicit residuals of integer triangular factors. |
| `polygons.json` | `polygons.py` and `words.cpp` use Gray enumeration and the Legendre recurrence. | `cyclic.py` and `cycles.cpp` use Hamming distances, cyclic representatives and Laurent polynomials. |

The angular tests near the hemisphere cover 1,936 secant vertices times 108 intervals of the squared projected amplitude. The matrices have scale $10^{10}$. The parameter `origin` gives the half-width of the stereographic interval in thousandths. The two `tests` lists give the values of the scalar completing the square, also in thousandths.

For the latitude variations the nodes have scale $10^6$. Scalar coefficients other than indices, periods and node locations have scale $10^{18}$. The paper specifies each field of the records. There are 14 nodes, 13 closed intervals, 54,529 triangle weights and 1,092 or 1,512 frequency tests depending on the path. The period is an angular spacing for the inequalities. Every common angular origin is integrated, and the remaining frequency classes are bounded analytically. Every interval between consecutive nodes is checked using three Bernstein controls.

The polygon input and its two enumeration programs come from [the earlier rotation calculation](https://github.com/nazeeh111/open-physics/tree/e157c7c36aac53ae7c1cba52198baae7ec3ec992/problems/werner-projective/symmetry). The two Python checks have been adapted to run here and assert the tighter printed constant of that lemma. The underlying construction is due to [Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/). This use of regular polygons is independent of the exhaustive search over dyadic rotations.
