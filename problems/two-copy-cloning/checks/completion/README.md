# Exact check for arbitrary fourth-label completions

At question 01, each player must use the six specified word positions for the first three labels. Both can act by arbitrary joint unitaries on the remaining two positions and their private spaces. At 10 both responses are unrestricted. The score in this family is at most $\tau/16$, where $\tau$ is the largest root of $u^3-14u^2+47u-26$. Two types of responses attain it. The first three labels at 01 remain a restriction on the original game.

## Reproduce the proof

From the two-copy-cloning directory, run the two independent exact checks.

```sh
python3 -IB checks/completion/check.py
node checks/completion/replay.mjs
```

Both use only standard libraries. Use Python 3.10 or later and a recent Node.js. Both check the file digests before decoding the coefficients. No optimizer or numerical eigensolver is needed.

* [multipliers.txt](multipliers.txt) has 546 rows. The last four integers encode $(a+bt+ct^2)/d$ with $t=2/(\tau-4)$. The four groups of zero identities contribute 142, 142, 200 and 62 rows.
* [kernel.txt](kernel.txt) gives 14 vectors on disjoint supports. An integer $h$ means coordinate $|h|-1$ has coefficient 1 for positive $h$ and $t$ for negative $h$. The sign selects the coefficient. All other coordinates are zero.
* [check.py](check.py) constructs a symmetric matrix of order 676 with 4,692 nonzero entries and verifies the null products in the cubic field. After dropping the first coordinate of each vector, it proves the matrix is bounded below by $1/100000$ times the identity on this coordinate subspace. It uses integer leading minors in 68 nonempty groups of order at most 48. All 662 pivots must be positive. The test also checks the equality rows and the Bell rechecks. It rejects a change of one in a multiplier from each group.
* [replay.mjs](replay.mjs) constructs the entries independently, verifies the null products with integer triples, and drops the last coordinate of each vector. It proves positivity on this second complement by interval elimination in reverse order with denominator $2^{160}$. All 662 lower pivot endpoints exceed $0.0000639$. This check is for the unshifted form. The quantitative bound uses the first check.

## Compare with the physical game

The following additional test requires NumPy.

```sh
python3 -IB checks/completion/physical.py
```

[physical.py](physical.py) compares the quadratic form against the full complex response matrices on all free inputs in 24 examples. It includes unequal private dimensions, eight attaining examples and 16 controls in which interchanging the two bit indices must cause a detectable discrepancy. Two further tests superpose both types of equality input with complex amplitudes, phases on the third label at 10 and changes of spectator bases. They test the eigenvector equation and the Schmidt triples. These floating-point tests check the translation from the game. The signs in the proof are established by the exact calculations above.
