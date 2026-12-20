# Signed residuals for the two-copy quantum cloning game

The two-copy score is the probability of passing both Bell tests. Both players know the question pair and may couple their responses across slots. The referee marginal is unrestricted. The estimates apply to every finite local dimension.

The main calculation gives

$$
\omega_2 \le
\frac{23455574688169176559657078543720157483}
     {40799997503040000000000000000000000000}
<0.574891572.
$$

The known score is $\tau/16=0.574815156205630\ldots$, where $9<\tau<10$ and $\tau^3-14\tau^2+47\tau-26=0$. The gap is less than $0.000076416$. The [strategy check](../../checks/strategies.py) reconstructs the original interval of Naig and Fenner and the cubic example. The [variational argument](../../paper/variational.pdf) and [residual bounds](../../paper/charges.pdf) supply the analytic ingredients for this calculation.

## What to run

Use the full project tree with Python 3.10 or later. Run these commands in this directory. No Python packages or numerical solvers are needed. Use a C++17 compiler with signed 128-bit integers. The physical expansion and the default finite-rotation generator call Clang++ directly. Keep the default assertions enabled. The factor expansions and full substitutions can take hours.

```sh
python3 -IBu ../../checks/strategies.py
python3 -IBu size.py
python3 -IBu test_extended.py
python3 -IBu bound.py --reverse
python3 -IBu direct.py
python3 -IBu finite.py
```

The [interval checker](../../checks/interval.py) combines the strategy calculation and the main upper proof in one command. Run `python3 -IBu ../../checks/interval.py --extended --threshold 0.57485 --threshold 0.574891572` in this directory. The first target remains unresolved and the value is strictly below the second. See the [eleven comparisons](../../checks/interval-extended.json) and [instructions to reproduce them](../README.md#replay-the-interval-receipt).

[bound.py](bound.py) is the main verification. It regenerates every signed coefficient from [the integer factors](factors.json.gz), checks the complete list, eliminates by differentiated rotations, verifies the large coefficients and five remaining totals, and runs both corrections. It uses the [relative permutation expansion](orbit.cpp) for the six ordinary squares. The option `--python-squares` does those products with unbounded integers in the [existing word verifier](../verify.py). The projected squares, variations and zero relations use the [variational verifier](../variational.py) in either case. The [size check](size.py) bounds absolute sums before cancellation. The [regression suite](test_extended.py) compares restrictions of all six factors with Python and checks failures on altered data.

[direct.py](direct.py) is a second expansion. It computes the Pauli phases in physical order and combines all 36 axis pairs explicitly for each ordinary block. The [C++ program](physical.cpp) first computes products of integer rows, then forms the sparse combinations for the physical rows on both sides. The test includes byte equality of all coefficients before elimination, then a first comparison using finite rotations. The program shares the input factors and their ordering with the main expansion. It uses the [earlier physical conventions](../../checks/variational_direct.py).

[finite.py](finite.py) uses the supplied coefficient list, finite rotations by $\pi/4$ and a direct expansion of the additional Gram square. It combines all signed coefficients before taking absolute values. It does not use the 445 selected terms or the five small-coefficient sums. It uses the same diagonal payment and input estimate as the main comparison. Its separate upper bound is

$$
\frac{1563704979219157729331915716916059899}
     {2719999833536000000000000000000000000}
<0.574891572.
$$

The [finite rotation generator](../../checks/rotations.cpp) compares 512 deterministic samples with the Python implementation. Use `--python-rotations` on either direct program to generate all finite relations in Python. Neither rotation calculation assumes that its relations span all possible constraints.

## Inputs and intermediate checks

| File | Role |
| --- | --- |
| [factors.json.gz](factors.json.gz) | Scale $10^{15}$, label order, six ordinary and 38 projected factors, three local and three joint variation factors, and 29,025 equation multipliers |
| [debits.json.gz](debits.json.gz) | A pair of integers for each of 6,208 rows. Their product is the signed diagonal entry |
| [correction.json.gz](correction.json.gz) | 227 word rows, an integer matrix with 54 columns and the coefficient $1253\cdot10^{21}$ |
| [ledger.txt.gz](ledger.txt.gz) | Intermediate comparison file containing the 512,564 signed coefficients before elimination, one per line |
| [large.json](large.json) | Intermediate list of the 445 nonconstant coefficients of absolute value greater than $10^{19}$ after derivative elimination |

The ordinary block orders are 1,572, 1,850, 1,902, 474, 376 and 34. The joint blocks have 76, 116 and 166 columns. For each input column, group the absolute values by branch and source, sum inside each group, square and sum again. The result over all columns is $38601796675418331994250240000$. This is below $10^{30}/4$.

The ledger has 381,203 nonzero entries. [ledger.py](ledger.py) checks its digest, uses 214,521 pivots, then verifies the diagonal terms and both parts of the residual. Its first comparison gives $9198291602438321696399984730561/(16\cdot10^{30})$. The finite calculation uses 244,242 pivots.

[debits.py](debits.py) verifies the signed diagonal by the two permutation identities and by expanding the changed terms. The [integer Schur test](../../checks/diagonal.cpp) requires every pivot to be positive. An order-dependent subtraction at each step covers entrywise truncation. The option `--reverse` runs the check in both orders. [correction.py](correction.py) expands the remaining square in two ways and checks the mixed input estimate, including the signs of the two directional derivatives. Opposite mixed questions cost one half of the mixed mass. Only the two endpoint questions get the factor one quarter.

### Shorter checks and their assumptions

- `bound.py --from-ledger` assumes the pre-elimination list and starts at the rotation equations. The command `ledger.py` stops after the first comparison.
- `bound.py --from-totals` assumes the two diagonal coefficients, 445 large coefficients and five small-coefficient sums. It still checks the diagonal matrices.
- `correction.py` additionally takes the diagonal payments as inputs. It checks the 54-column correction, the projection and the final fraction.
- `direct.py --table-only` checks the independent expansion input and prints its digest. The option `--from-ledger` instead uses the stored ledger for the first finite-rotation comparison.

The compressed factor file has SHA-256 `e3194b5835a02e339c500e63a72598849b7311b4d46ebd5372c6938c55fa9b2c`. The decompressed signed list, including its last newline, has SHA-256 `f2c6c42f09f26b231c9ad622b27e3830e147630fd0090ebbbcee219fd42bd14f`.

For the proof of the auxiliary inequalities and the earlier bounds, see [the project notes](../../README.md). The integer checks are external to the Lean development.
