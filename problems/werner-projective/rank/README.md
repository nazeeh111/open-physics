# Rank five in the order-three Grothendieck inequality

For every nonzero real finite coefficient matrix $M$ of rank at most five, the sign maximum $C$ exceeds $0.692004$ times the vector maximum $Q$ in dimension three. A violation at $173/250$ also requires $\zeta<0.1992$ for every factorization specified in Section 1 of the paper. This excludes some Bell inequalities. The unrestricted question remains open.

Run `python3 verify.py` from this folder or `python3 anc/verify.py` after extracting the source archive. The full offline run needs Python 3.11 or later with assertions enabled, its standard library, a little-endian host and a C++20 compiler with signed 128-bit integers. The checker uses `c++` by default. Set `CXX` to the compiler path if necessary. It builds in a temporary directory. No solver, external data files or network are needed.

## Components

| Option | Work done |
|---|---|
| `--only scalars` | Input digests, coverage of all values of $d$, sign and size conditions, total weights, curvature bounds and final scalar deductions |
| `--only profiles` | Both integer spherical projections and both filter calculations, the discrepancy from each supplied polynomial and a comparison of the two projections |
| `--only cosine` | First grid with cosine coefficients, half-angle enclosures and the exact maximum of a quadratic on the allowed interval |
| `--only legendre` | Second grid with a rounded Legendre recurrence, angles from Taylor series, and separate endpoint and discriminant tests |

All options include the scalar checks. Run without options to verify the entire result. Each component exits unsuccessfully on a failed comparison. `SHA256SUMS` lists the program and data hashes.

## Inputs

The proof uses the independent product distribution given by the two lists of factor lengths. Under this distribution, $x$ is the absolute inner product of the unit factor vectors. The variable $t$ is the inner product of the maximizing physical directions multiplied by the coefficient sign. The variable $y$ is the difference of two quadratic forms in the maximizing directions. The scalar $d$ is the Frobenius norm of the difference of their second moment matrices. In particular $y$ can have nonzero mean. Its second moment bound in Section 2 includes $+d^2/2$.

- `profiles.json` contains 26 pairs of response arrays with 1,024 sectors per half-circle, threshold denominator 256 and 4,096 interpolation substeps. Each row of `laws` gives nonnegative weights in units of $10^{-12}$. The weights are used without normalization. Each row of `coefficients` gives a polynomial approximating the corresponding weighted sum of response correlations after subtracting their weighted linear term at $v_*=0.692002$. Coefficients use the odd Legendre basis of degrees 1 through 1,023 and the same scale.
- `parameters.json` contains ten interval comparisons. The first three columns give the two endpoints and center in units of $10^{-3}$. The other six columns give $k,p,q,g,\beta,\lambda$ in units of $10^{-9}$. The file covers $0\le d\le\sqrt{2}$ including both endpoints.

## Verification

The two integer projections differ by at most $7.85\cdot10^{-14}$ in absolute sum over 512 degrees for each pair. Each computation separately bounds the error of the two supplied polynomials by $10^{-5}$ including projection and filtering. The grid tests use the polynomials with that allowance. The spherical sums terminate by orthogonality. Each grid uses its own interpolation cost in both angles, and the scalar quadratic test covers the full allowed interval for $y$.

The underlying projection programs and their arithmetic proofs come from [Spherical sign tests, Appendices A and B](https://github.com/nazeeh111/open-physics/blob/6d49b4f38b2cfb17320d77af5b2d70b618c3fc10/problems/werner-projective/paper/werner.pdf). The starting profiles derive from the [Marseille Team Maths certificate](https://doi.org/10.5281/zenodo.25087810), version 1.0, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The boundary shapes, resolution, weights and objective were changed.
