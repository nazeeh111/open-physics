# Checks for Complementary correlations on every qutrit plane

[Paper](../../paper/twin.pdf) · [LaTeX](../../paper/twin.tex) · [Bundled source](../../paper/arxiv/twin.tar.gz) · [Lean coverage](../../lean/Twin.md)

Let $\lambda_1\ge\lambda_2\ge\lambda_3$ be Bob’s marginal eigenvalues. Theorem 1.1 proves the sign for $2^{1000}\lambda_3\le\lambda_2$. This includes all rank-two qutrit marginals. It does not cover arbitrary rank-three marginals.

## Replay

From this directory use Python 3.10 or newer and a C++17 compiler with signed 128-bit integers. The program uses `c++` by default. The environment variable `CXX` may name another compatible compiler. No network access or third-party Python packages are required for the proof.

~~~sh
python3 -IB replay.py
python3 -IB bundle.py --replay --build --compare
~~~

The first command checks the local files against [the input manifest](inputs.sha256), repeats the rational tests and covers all nine closed parameter ranges. The second checks the archive against the source files before replaying the same tests in a new directory. It runs pdfLaTeX three times there and checks the resulting PDF byte for byte. Exact PDF reproduction needs the same TeX installation, packages and fonts. Use `--build` without `--compare` to test a different TeX installation.

## What is proved computationally

- [hessian.py](hessian.py) checks the two curvature polynomials of Section 3 by Bernstein coefficients with exact subdivision. There are 480 entries in the first check and 4,608 in the second. One entry is zero, as allowed by the proof.
- [scalar.py](scalar.py) checks the one-variable bounds, including the 340 closed subintervals used to support the mixed entropy, the series tails and the constants in the third-eigenvalue argument.
- [main.cpp](main.cpp) covers the nine ranges in equation (21) using [fixed.hpp](fixed.hpp). The code discards a box only by proving infeasibility, or accepts it by proving the required strict inequalities on that box. A failed search leaves the cover incomplete. [oracle.hpp](oracle.hpp) contains the algebra for the endpoint and spatial matrices, evaluated both on doubles and on rigorous affine enclosures. The floating point routine only proposes witnesses. Every accepted witness is checked after conversion to rationals on a mesh of $2^{-21}$.
- [examples.py](examples.py) checks the rank-four, rank-five and rank-six direct sums of Section 9, including the spectra, two measured tables, entropy signs and comparisons. The example with an additional off-diagonal block is proved analytically in the paper. All entropy intervals for the three direct sums use the support formula, so no logarithm is evaluated at zero.

To repeat only one range, for example test 2, run

~~~sh
d=$(mktemp -d)
c++ -std=c++17 -O3 -ffp-contract=off -ftrapv main.cpp -o "$d/cqc-plane"
"$d/cqc-plane" 2
~~~

The second optional argument bounds the number of visited nodes. The third and fourth select endpoints in 64ths from `0,16,32,48,64`. For instance `2 8000000 16 32` covers just the second quarter of test 2. A one-node limit gives `INCOMPLETE` and a nonzero exit. Omit all arguments to check the full range. A successful run of `replay.py` ends with `All nine interval covers passed.`

### Reference run

The table lists terminal cells from the archived source. Changes in the floating point proposal path can affect the counts. The proof requires successful coverage, with integer checks in every branch.

| Test | Certified | Excluded as empty | Greatest depth |
|---:|---:|---:|---:|
| 0 | 84,629 | 2,888 | 25 |
| 1 | 115,757 | 4,299 | 26 |
| 2 | 452,234 | 24,922 | 26 |
| 3 | 93,721 | 15,076 | 23 |
| 4 | 201,093 | 14,219 | 23 |
| 5 | 98,716 | 5,134 | 21 |
| 6 | 198,572 | 7,482 | 21 |
| 7 | 130,911 | 5,862 | 21 |
| 8 | 105,482 | 8,745 | 21 |
| Total | 1,481,115 | 88,627 | 26 |

## Separate comparisons

[algebra.py](algebra.py) solves the three-score systems by direct rational elimination in 576 cases, checks the differences of the endpoint coefficients and verifies 1,152 divided differences with both derivatives, including repeated arguments. It runs automatically. These finite comparisons test formulas independently of the proof of the cover.

[physical.py](physical.py) is optional and requires NumPy. Run `python3 -IB physical.py`. It compares the Hermitian restriction with the matrix expressions on 320 plane examples, including a product, vanishing columns and equal nonzero marginal eigenvalues. These floating point checks contribute no sign decisions.
