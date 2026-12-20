# Verification of the fourth-power trace bound

[Paper](../../paper/rotation.pdf) · [TeX](../../paper/rotation.tex) · [Source with certificates](../../paper/arxiv/rotation.tar.gz) · [Lean coverage](../../lean/Rotation.md)

Theorem 1.1 applies at every rank. The absolute values $x,z$ of the two measured Pauli means must satisfy $0.400\le(x+z)/2\le0.455$ and $|x-z|\le0.005$. The magnitude of the perpendicular Bloch coordinate must be at most $0.002$. The bound in bits is the sum of the conditional-mean variances divided by $500000\ln 2$. Divide by $100000\ln 2$ instead when both $x,z$ belong to $[0.408,0.411]$ or both belong to $[0.449,0.451]$. The qutrit marginal is unrestricted.

## Replay from the bundled source

Use Python 3.9 or newer and a C++20 compiler with signed 128-bit integers. Building the paper also requires pdfLaTeX with AMS classes, Latin Modern, microtype and hyperref. From this directory run

```sh
python3 -B verify.py --replay --build
```

Without flags [verify.py](verify.py) compares every file to the digest list and to the regular members of the archive. The replay runs the archive programs from a new temporary directory, with Python assertions disabled. All required checks in those programs are explicit. The build uses the extracted TeX source with shell escape disabled. To require identical PDF bytes on the same TeX installation, use `--compare` in place of `--build`. The release run produced 17 pages. No semidefinite solver, downloaded tables or floating-point optimizer are needed to verify the proof.

### What the programs check

- [gram.py](gram.py) checks equation (27) of the paper. Each of [small.json](small.json), [middle.json](middle.json) and [first.json](first.json) specifies ten matrices with a common positive denominator and an equality multiplier. They implement rows a, b and c of the parameter table in Section 4. The verifier checks integer coefficients after Weyl multiplication and the sign average, with 7,069 coefficient orbits in each run. It proves positivity by factoring a scaled integer matrix and checking strict diagonal dominance of the residual.
- [boxes.py](boxes.py) takes the [corner data](boxes.dat) and [angular polynomials](profiles.dat). It uses directed integer arithmetic for the derivatives, analytic strip estimates, skew terms and all 169 quadrature nodes. The earlier two squares use eight rows of data. The remaining 38 rows give the endpoints of 18 intervals for the average, each paired with the two endpoints of the half-difference. The program checks the derivative bounds for both endpoints on each entire interval. Nineteen rows combine two polynomial certificates using rational weights. The sign change of the third coordinate is accounted for by complex conjugation and reversing the integration variable.
- [boxes.cpp](boxes.cpp) treats a continuum of angles on each cell by rational polynomial division, remainder bounds and bisection. The cell at the origin is split into two cones so that the zero is exact. Each of the 46 listed vertices has 120 unordered cell pairs. This gives 5,520 cells. The maximum subdivision depth in the replay was 16.
- [examples.py](examples.py) bounds the four gaps by rational intervals. The rank-four cases have two exact zero eigenvalues. Their contributions are set to zero before evaluating logarithms.

The numerical search for matrices and angular parameters furnished inputs to these proofs. The checks use only the displayed construction and the stored rational witnesses.

## Separate checks

Run the following without disabling assertions.

```sh
python3 -B gram_direct.py small.json
python3 -B gram_direct.py middle.json
python3 -B gram_direct.py first.json
python3 -B mixed_direct.py
python3 -B endpoints.py
python3 -B controls.py
```

The [direct polynomial check](gram_direct.py) constructs three-by-three matrices over the Eisenstein integers. It sums the three phases explicitly and uses a reversed order for a second integer factorization. After expansion there are 4,600 nonzero monomials on each side in each case. The [direct state check](mixed_direct.py) uses rational matrices and characteristic polynomials. It uses real parts of the Fourier projectors for the probabilities because the four states are real. Its independent decimal logarithms are diagnostic. The rigorous bit intervals below come from `examples.py`. The [endpoint check](endpoints.py) verifies the two angular bounds and the variance constant in Section 5. The [controls](controls.py) reject a one-unit change to a certificate, a matrix with a negative eigenvalue, a vanishing pivot and invalid parameters.

| Both means | Rank | Strict lower bound in bits | Strict upper bound in bits |
| --- | ---: | ---: | ---: |
| $593933/1450000$ | 4 | 0.004896434756 | 0.004896434757 |
| $593933/1450000$ | 6 | 0.011255448396 | 0.011255448397 |
| $9/20$ | 4 | 0.005519625960 | 0.005519625961 |
| $9/20$ | 6 | 0.012194390413 | 0.012194390414 |

The example gap is $I(A:B)-I(X:R)-I(Z:Q)$. These examples illustrate the theorem. The bound on the full regions is established by the uniform estimates in Sections 2–7.
