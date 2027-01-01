# What does a small rotation cost?

[Paper](../../paper/fourth.pdf) · [LaTeX](../../paper/fourth.tex) · [Source archive](../../paper/arxiv/fourth.tar.gz) · [Global question](../../ROUTES.md)

Starting at the three-cycle strategy, perturb Bob’s two mixed responses together. Optimize the input state and all of Alice’s channels. The calculator bounds the coefficient $c$ in the loss of winning probability

$$
w_*-w(\varepsilon) = c\varepsilon^4 + O(|\varepsilon|^5).
$$

Here $w_*$ is the score of the cycle, approximately 0.5748151562. Smaller $c$ means the optimized score falls more slowly. The expansion holds with the input matrices fixed. It gives no error bar at a chosen nonzero step and no global upper bound.

## Try the three examples

Run from this directory with Python 3.10 or later. Only the standard library and the project’s [exact cubic arithmetic](../readouts.py) are needed.

```sh
python3 -IB . --example same
python3 -IB . --example cross
python3 -IB . --example unused --json
```

| Five angles | Only rotations | With optimal quadratic corrections |
| --- | ---: | ---: |
| X, Y, 0, 0, 0 | 0.102416774 | 0.102416774 |
| X, 0, 0, Y, 0 | 0.103697286 | 0.094579510 |
| X, 0, 0, Y, Z | 0.309897975 | 0.291960660 |

The values in the table are rounded. In the third row a label absent from the starting strategy affects the answer. Dropping its Gram constraint would give 0.291575794 in the last column. A Gram matrix records all pairwise inner products of a list of vectors. On this label the amplitudes begin at order two, so their inner products first matter at order four.

## Use other matrices

Give the five angles in the order of the generators $iX,iY,iZ$ on the first qubit and $iX,iY$ on the second. Each angle acts on the same private space. Matrices must be square, Hermitian and of equal size. Enter an integer or a quoted rational such as `"3/5"` for each real number. A complex entry is `[real, imaginary]`. The strings `"X"`, `"Y"`, `"Z"` abbreviate the Pauli matrices. The value `null` takes the zero matrix of the inferred size. The all-null input uses size one.

```sh
python3 -IB . --angles - --json <<'JSON'
[
  [[0,"1/2"],["1/2",0]],
  null,
  null,
  [[0,[0,-1]],[[0,1],0]],
  "Z"
]
JSON
```

Use `--angles filename.json` to read a file. No block decomposition is needed. For example, on the direct sum of the first two rows above, the first row wins with fixed rotations and the second wins with free corrections. The tests mix the blocks by a change of basis before evaluating this example.

- `fixed` uses the rotations in equation (2) of the paper with both quadratic corrections zero.
- `free` minimizes the coefficient over all pairs of fixed skew-Hermitian quadratic corrections to Bob’s gates. The paper also gives a semidefinite program for two specified corrections.
- `coefficient` encloses the answer with outward rounding. For commuting angles both values are zero.
- `unused_cost` bounds the difference from the optimum obtained by omitting the final constraint. A true or false `omission_is_exact` is decisive. A null value leaves this equality undecided for a reducible input.
- An exact entry `[a,b,c,d]` in the cubic field represents $(a+bs+cs^2)/d$, where $5<s<6$ and $s^3-2s^2-17s+2=0$.

The general case uses a floating-point search to suggest a multiplier. Rational checks verify both sides of the interval. Try `python3 -IB . --example three --steps 0 --json` for a valid coarse bracket, then remove `--steps 0`. A small number of steps can leave a wide bracket. The normal and orthogonal-range cases need no search. The implementation is intended for small matrices.

## Reproduce the proof

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB base.py
python3 -IB series.py
python3 -IB physical.py
python3 -IB reduce.py
python3 -IB weights.py
python3 -IB tests.py
```

| Check | What it verifies |
| --- | --- |
| [Base](base.py) | Gap on the kernel complement, eight marginal coordinates and the price of an imbalance |
| [Series](series.py) | Fourth-order expansion and all 309 rows of the supplied quadratic form |
| [Physical derivatives](physical.py) | Independent expansion in the physical qubit coordinates, all 2,320 oriented trace coefficients, a complex matrix example and a reverse elimination |
| [Elimination](reduce.py) | Both 15 by 15 matrices, positivity margins and the target on the unused slots. Add `--json` to print exact entries |
| [Weights](weights.py) | Every positive ratio of two summand weights, by checking the 13 coefficients of six sectors |
| [Tests](tests.py) | Table values, hidden and repeated summands, a commuting summand, invalid inputs and negative controls |

The compressed file `quadratic.json.gz` contains only integers. Its two elements are the 309 sparse rows and the number 294 of variables preceding the commutators. In row $i$ each record `[j,a,b,c,d]` gives entry $(i,j)$ of the symmetric matrix, starting at zero. Omitted entries in the upper triangle vanish. Both expansions test this table against the gates. The [linear algebra](linear.py) and [matrix cost](price.py) used by the calculator implement Section 8 of the paper.

The proof of the expansion, including recovery at singular weights, is mathematical. These scripts verify its finite calculations. The [Lean scope](../../lean/README.md) is separate.
