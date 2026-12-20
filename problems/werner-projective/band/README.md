# Reproducing the common spherical filter

This package checks the lower bound $v_c>0.69198527604950$ and the three-step construction of a local rule at $0.691985276049$. The bound $J_*<0.69198527509$ applies to one optimization with fixed responses, fixed mixture weights, a common latitude law and a tail energy allowance of $0.000149237$. Even dropping all omitted costs gives a guarantee below $0.6919855378$ for this fixed mixture. Giving the 72 matched pairs arbitrary probabilities and separate latitude laws still leaves the guarantee using every actual residual below $0.691985541$. These comparisons concern the stated methods. They do not give an upper bound on the true critical visibility. The single-copy projective problem at $173/250$ remains open.

## Run

Use Python 3.12 with the standard library and a C++20 compiler with signed 128-bit integers, enabled assertions and two's-complement arithmetic. Use a little-endian host with a 32-bit `int` and a 64-bit `long long`. Select a compiler executable with `CXX` if needed. The default is `c++`. The temporary directory must permit execution. The computations run offline.

From this directory or the extracted `anc` directory run

```sh
shasum -a 256 -c SHA256SUMS
python3 -ESBu verify.py
```

The second command verifies the four input digests and all numerical hypotheses. The two degree-4095 projections can take hours. The command exits on any failed check. The final comparison uses every unrounded rational enclosure. Decimal summaries are for readers.

The following commands run individual parts, each with input digest checks.

| Command | Checks |
|---|---|
| `python3 -ESBu verify.py --part smoke` | Compiler, hemisphere and opposite-height inputs, Gaussian constants |
| `python3 -ESBu verify.py --part profiles` | Both full projections, cross products and energies, with comparison of all 147,456 entries of each kind and both bounds for separate latitude laws |
| `python3 -ESBu verify.py --part filter` | Lower bound for the proposed latitude law from the common table, including the Gaussian steps |
| `python3 -ESBu verify.py --part ceiling` | Uniform dual bound for all common latitude laws from the same table |
| `python3 -ESBu verify.py --part model` | Rational visibility recursion and direct integer inequalities after clearing denominators |

The two short polynomial checks require the error bounds established by `profiles` to give conclusions for the actual response pairs. The opposite, nonlocality bound quoted in the discussion uses previous work. No sign-search coverage is needed for any proof in this package.

## Inputs

- `profiles.json` stores the original 72 positive integer weights, two longitude rows per pair, 4,096 signed heights in each row on a half-circle, the interpolation parameter `H=1024` and the number `K=2048` of retained odd degrees. Normalize the weights by their sum. The formula for each response, including the fractional strip, is in Section 4.
- In `method.json` the scale is $D=10^{21}$. Entry $j$ of `c` gives the common coefficient for degree $2j+1$ multiplied by $D$, starting with $j=0$. Each of the 47 pairs $[t,w]$ in `law` gives dot product $t/D$ and an integer weight to divide by the sum of all such weights. The smoothing exponent `p` is 650,000,000. Each of the 29 pairs $[n,v]$ in `high` gives the signed dual coefficient $v/D$ of degree $n$. There are no omitted nonzero dual coefficients above degree 4,095.
- In `mixture.json`, `weights` gives 72 nonnegative integer weights to normalize by their sum, one of which is zero. The vector `c` at the same scale gives the new reference moments. Both calculations use the same 47 latitudes and smoothing exponent. The new weights certify a larger guarantee than the upper bound for every common filter with the old weights, even when charged $0.00014924$ for the omitted energy.
- In `all72.json`, entry $j$ of `y` is a dual multiplier for odd degree $2j+1$, scaled by $10^{16}$. The first multiplier is one. The same multipliers are tested on every pair in the separate-law proof.

## Arithmetic

- `ascending.py` with `moments.cpp` integrates the responses by increasing degree at fixed order. `descending.py` with `orders.cpp` and `trig.py` descends in order at fixed degree and uses differences of endpoint values. The component error lemmas are in Appendices A and B of the [spherical sign tests](https://github.com/nazeeh111/open-physics/blob/6d49b4f38b2cfb17320d77af5b2d70b618c3fc10/problems/werner-projective/paper/werner.pdf). Both paths now return squared norms. Separate radical and normalization calculations bound the missing energy and the aggregate error against the same table.
- `latitude.py` checks the smoothing factors and Legendre values one degree at a time. `odd.py` uses only odd degrees and rounds paired factors. Both take all odd degrees through 80,999 and charge the full remaining range by monotonicity of the smoothing factors.
- `bernstein.py` expands the dual gap in distance to the pole through order 800, bounds the remainder, then certifies the polynomial by subdivision. `interpolate.py` uses an independent coordinate, ordinary Legendre values and 16-node interpolation on 1,456 intervals with a complex derivative bound. Both cover the whole interval including the endpoints.
- `curves.py` and `grid.py` check each pair separately using the respective projection tables. One proof expands the prefix of each polynomial at the endpoint. The second evaluates it at 36 rational nodes and uses a derivative bound on each interval. The two proofs use 1,296 intervals each and charge all higher terms on each interval in absolute value.
- `gaussian.py` verifies the covariance constants, weights, three rational updates and the reciprocal comparison. The construction is analytic. The checker never samples Gaussian random numbers.

## Attribution

The profiles and original weights are unchanged from [Spherical sign tests and the two-qubit Werner threshold](https://github.com/nazeeh111/open-physics/tree/6d49b4f38b2cfb17320d77af5b2d70b618c3fc10/problems/werner-projective). They were fitted, reweighted, modified and quantized from [Marseille Team Maths, version 1.0](https://doi.org/10.5281/zenodo.25087810), made available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The latitude approach and remaining-energy estimate build on [Sebastian Pokutta's proof](https://lemmata.iol.berlin/grothendieck-lower-bounds/profile-latitudes/). The present filter, dual polynomial, Gaussian update and checks are described in the accompanying manuscript.
