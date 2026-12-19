# Checking the weighted information inequalities

[Paper](../../paper/hidden.pdf) · [LaTeX](../../paper/hidden.tex) · [Archive](../../paper/arxiv/hidden.tar.gz) · [Lean proofs](../../lean/Hidden.md)

From the problem directory with Python 3.10 or later, run

~~~sh
python3 -IB checks/hidden/verify.py
python3 -IB checks/hidden/verify.py --replay
python3 -IB checks/hidden/verify.py --build
~~~

The first command checks the [SHA-256 list](inputs.sha256) and reads the archive, requiring exactly the nine regular files with the expected contents. The second runs all eight programs in an extracted copy. They use the standard library. The third compiles the extracted article with pdfLaTeX, including three passes for the references. Use `--compare` in place of `--build` to also check PDF identity on a matching TeX installation. To reproduce the source bundle, give `--pack` an unused output path.

## Pauli weights and applications

* [weights.py](weights.py) checks the two pairs $(76/77,23/27)$ and $(24/25,323/359)$ by expanding polynomials with integer arithmetic. [interpolate.py](interpolate.py) reconstructs the transformed polynomials independently by forward differences. All 106 coefficients are positive. The two programs check the constants and the strict margins in Theorem 1.1.
* [limitations.py](limitations.py) tests what the two separate weighted inequalities can prove with arbitrary choices of coefficients. The formal values $C/M=0.4104$ and $0.7249$ are used to give upper bounds on the conclusion of that method. No state is asserted to have these statistics.
* [controls.py](controls.py) constructs the states and projectors from Section 4 in $\mathbb Q(\mathrm i,\omega)$ for a primitive cube root $\omega$. It checks the projective bases and overlaps, joint and marginal traces and positivity, and encloses the spectra by characteristic polynomials and signs in $\mathbb Q(\sqrt3)$. Zero eigenvalues are removed by exact factorization and contribute zero to the entropy. The program bounds logarithms by rational series and prints both conditional Jensen differences.

The output uses units of $10^{-10}$. With $M$ the paired sum, $C$ the crossed sum and $Y_0$ the sum for the third Pauli measurement, three checks give the following strict intervals in bits.

| Rank of state | Ranks on qubit and qutrit | Sufficient test | $I(A:B)-M$ |
|---|---|---|---|
| 4 | 2 and 2 | $C\ge29M/40$ | $(0.0681802157,0.0681802158)$ |
| 6 | 2 and 3 | $C\ge29M/40$ | $(0.0175381134,0.0175381135)$ |
| 6 | 2 and 3 | $Y_0\ge2M/25$ | $(0.0085558771,0.0085558772)$ |

## Varying the third coordinate

A [supplementary calculation](axis.py) for the online example is included in this directory, separately from the eight programs in the article bundle. Run it from the problem directory with `python3 -IB checks/hidden/axis.py`. Use the last state in Section 4, replacing $e$ by $k/1000$ for each integer $k$ from 0 to 100. All the component Bloch radii stay below one and the occupied qutrit rays continue to span the full space.

The program evaluates all six tables by exact arithmetic and encloses the informations using the logarithm bounds in the paper. The original and crossed sums are constant. The lower bound from the second formula in Theorem 1.1 is stronger throughout this range. It is positive precisely for $k\ge3$ on the grid. The simpler test $Y_0/M\ge2/25$ starts at $k=88$. A negative lower bound for $k=0,1,2$ leaves the sign undecided by this estimate.

## Sharpness and the Hessian

Theorem 5.1 reduces a Hessian inequality over the open qubit ball to two scalar parameters on the unit square. [identities.py](identities.py) checks the polynomial rearrangements. Three calculations verify the Hessian condition over the whole domain. Each starts with the full square and subdivides until every part passes.

| Program | Method | Squares |
|---|---|---:|
| [recip.py](recip.py) | Reciprocal and Schur complement estimates | 1,555 |
| [detcheck.py](detcheck.py) | Independent determinant and axis bounds | 14,929 |
| [tree.py](tree.py) | Rational function enclosures used by Lean | 1,915 |

The last verification uses 988 direct and 927 refined squares through depth seven. The [Lean proof](../../lean/Hidden.md) verifies its own finite tree inside the kernel. It proves both inequalities and the optimality of their common coefficient. The paper explains the extension to the closed ball and the meaning of the weighted term at a pure endpoint.
