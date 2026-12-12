# Replaying the unrestricted bound

Run the following here with Python 3.10 or later. The main verifier needs only the standard library.

```sh
python3 -IB verify.py accepted.json.gz
```

The checker adds the objective and nonnegative squares, identifies signed moments and performs rational elimination using rotation identities. It accepts a rectangular factor for each square block, so there is no numerical test of positive semidefiniteness. Its final floating-point line is a display of an already computed fraction.

| Quantity | Exact value |
| --- | ---: |
| Scale | 100000000000000 |
| Endpoint coefficient | 46024515712934785225154888576 |
| Split coefficient | 46024515665220009248408885440 |
| Absolute residual away from these two coefficients | 53646195035204206613216 |
| Bound | 1438267792472806888417546931 / 2500000000000000000000000000 |

The certificate contains 6,335 labels and five rectangular factors. The order of the labels chooses pivots. The checker constructs the identities itself, uses 1,355 pivots, and accounts for every remaining coefficient. The proof of the correspondence between this calculation and the game is in [Sections 2–5](../paper/accepted.pdf).

### Independent computation

From this directory, `python3 -IB ../checks/direct.py` uses Clang++ with signed 128-bit integers and overflow trapping. This optional check pins the input SHA-256, expands the physical rows without the relative-permutation shortcut, and computes Pauli phases using the binary exponents of X and Z. It verifies a digest over the entire unreduced integer coefficient list.

It then averages over rotations through π/4 in all three coordinate planes. This alternative elimination gives 1,435 pivots and the independent upper bound

```text
1438267801449409770401366627 / 2500000000000000000000000000
```

Finally it feeds the direct integer expansion to the primary elimination routine and checks both coefficients, the residual and the bound in the table. The two rotation calculations use different pivot lists. A residual estimated by the sum of absolute values need not be invariant under a change of coordinates.

### File digests

```text
f10585e6fd548ffb374625bf80c8138c419dae985ebf8f4c39f291751b84682d  accepted.json.gz
2cabe8a1628188facdfe7aec28ecae3fbee3eee8eb2f7bdc7b88dafb6821144a  verify.py
309afc34d38ead1e01bf959d32676a5565a3ab3e2cee68cdee1ce1a3c5fe192b  direct coefficient stream, one signed decimal per line with LF endings
```
