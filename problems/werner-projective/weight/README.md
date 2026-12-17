# Locality through eight measurement axes

The complete checker runs offline from this directory with `python3 verify.py`. From the unpacked LaTeX bundle use `python3 anc/verify.py`. It needs Python 3.11 or newer with assertions enabled and a little-endian machine with a C++20 compiler supporting signed 128-bit integers. The compiler command defaults to `c++`. Set `CXX` to its path to change it. The driver builds the programs in a temporary directory. No optimization solver, Python packages, network or upstream archive is required.

## Checks

| Command | What it verifies |
|---|---|
| `python3 verify.py --only seven` | Two spherical calculations for the seven-axis and sparse results. It checks the rank, majority and parity comparisons. |
| `python3 verify.py --only columns` | Integer polynomial comparisons for the eight-sign law, including all 143 nontrivial row types. |
| `python3 verify.py --only replay` | Independent implementation in Python, using unbounded integers. It re-enumerates all row types, regenerates the orbit sums and contracts the squares separately. |
| `python3 verify.py --only sphere` | Two independent integrations of the nineteen spherical rules and two full-interval tests for the cubic correction. |
| `python3 verify.py --only scalars` | The implications for visibility, block partitions and the absolute weight of each column with nine columns. |

The full command runs all five. A failed comparison exits with nonzero status. The Python replay can take substantially longer than the compiled polynomial check. `SHA256SUMS` lists the input and program digests. The checker also pins the three JSON inputs before using them. Both sign-law checks enforce the margin of $6\cdot10^{-6}$ and verify the three reported polynomial floors.

## Data and normalization

- `profiles.json` gives the nine pairs for the majority correction. Normalize the positive integer weights by their sum. The slope is scaled by $10^{14}$.
- `profiles8.json` gives nineteen pairs, the weight of the sign distribution in `eight`, the ten polynomial orbits and the four power coefficients of the cubic in increasing order. Normalize the nineteen weights and `eight` by their common total $10^{15}+1$. The polynomial coefficients are scaled by $10^{14}$. Orbit representatives are zero-based indices of pairs in lexicographic order. Use each distinct image once under permutations of the eight vertices.
- `squares.json` gives integer factors scaled by $10^{11}$. Key `0` tests the probability polynomial. Each other key is a nonincreasing string of positive row entries with zeros omitted. A block `[k,d,rows]` uses tensor words of length `k` and scalar monomials through degree `d`. Tensor words come first, in lexicographic order. Within each word the monomials are ordered by degree and then lexicographically by nondecreasing edge indices. The empty product is one. The paper gives the symmetrization and the residual inequality.

Each spherical response has 1,024 equal sectors on a half-circle, extended by oddness. The parameter `H` is 256 and each threshold step has 4,096 interpolation substeps. The taper has degree `K` equal to 512 before squaring. Orthogonality removes every degree above 1,024. Oddness removes all even degrees from the spherical rules.

## Replay details

`forward.py` and `moments.cpp` integrate the spherical harmonics by increasing degree for each order. The filter multipliers are exact. `cosine.py` and `cosine8.py` use a cosine expansion with half-angle intervals. `reverse.py` and `orders.cpp` descend in order at fixed degree. `square.py` brackets the multipliers. `polynomial.py` and `legendre.py` generate angles by arctangent and Taylor series and evaluate the rounded Legendre recurrence. Both computations include the cost between angular nodes and their own projection charge from [Spherical sign tests, Appendices A and B](https://github.com/nazeeh111/open-physics/blob/6d49b4f38b2cfb17320d77af5b2d70b618c3fc10/problems/werner-projective/paper/werner.pdf).

For the majority bound, the two uniform upper bounds in $10^{-15}$ units are `1048439712796` and `1048439712785`. For the eight-axis bound the two uniform lower bounds in those units are `72351189` and `72190881`. The minimum polynomial margin in $10^{-12}$ units, rounded down, is `6009955` on `33322111`. The compiled and Python arithmetic checks share the inputs. Each computes its own comparisons.

## Scope and credit

Locality at $0.692007$ holds when either party uses at most eight measurement axes and the other has any finite menu. The seven-axis construction works at $0.6920135$ on any specified pairs with at most seven per row or at most seven per column. The paper gives an additional tree condition for eight-element blocks. The unrestricted case at $173/250$ remains open.

The response pairs derive from [Marseille Team Maths, version 1.0](https://doi.org/10.5281/zenodo.25087810), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), via the spherical profiles in the earlier paper. The boundaries, weights, mesh and approximation objectives were changed. The reduction to finitely many sign tests follows [Marseille Team Maths, Section 13](https://hexagonmath.org/2612.01243v2).
