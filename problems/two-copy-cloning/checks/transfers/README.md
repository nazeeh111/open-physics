# Test a pair of amplitudes in two-copy cloning

A single set of matrices stands for many choices of the players' private spaces. These checks let you ask whether **any orientation of the four address rows** could beat the cubic score for that input. They use the [trace comparison](../../paper/transfers.pdf) and [two-matrix formulation, Theorem 2.1](../../paper/twolabels.pdf#page=5).

Run these commands from the two-copy cloning directory. The tests and verification use the Python 3.10+ standard library. Only the optional search and random trials need NumPy.

```sh
python3 -IB checks/transfers test checks/transfers/cycle.json
python3 -IB checks/transfers test checks/transfers/oblique.json
python3 -IB checks/transfers verify checks/transfers/oblique.json checks/transfers/oblique-check.json
```

The first input gives equality. The second has noncommuting amplitudes. The first test on it is inconclusive. The third command uses a certificate to prove the comparison for **every** orientation of those same amplitudes.

## Read the result

| Result | What it proves |
| --- | --- |
| Certified | For these data the cubic upper bound holds, even after omitting the nonnegative transpose correction. |
| Undecided | The tested inequalities do not decide the question for these data. |
| The corrected comparison fails | An exact negative margin in the inequality equivalent to the game upper bound. The supplied archive contains no such result. |
| Check failed | Invalid input, an invalid certificate, or a failed search. The command exits with a nonzero status. |

The reported endpoint quantity is a **squared norm divided by the input mass**, so it can exceed one. It is not a winning probability. The budget is the largest value of that ratio allowed by the stronger inequality. A certified upper endpoint at most the budget suffices. A lower endpoint above it would still require checking the correction. The margin is twice the paper’s $\mathcal L$ plus the correction, with the correction omitted on lines labeled uncorrected. The program uses exact signs including at equality. Only the displayed decimals are rounded outwards.

## Supply different matrices

Use a JSON object with the three square matrices `X0`, `X1`, `U`. Entries must be real. The first two matrices must be symmetric, their product must vanish, and `U` must be orthogonal. All have the same positive order and at least one amplitude is nonzero. Zeros in a list, repeated eigenvalues and singular matrices are allowed.

```json
{
  "X0": [[1, 0], [0, 0]],
  "X1": [[0, 0], [0, "-2/5"]],
  "U": [["3/5", "-4/5"], ["4/5", "3/5"]]
}
```

Entries can be integers, quoted fractions, quoted finite decimals, `"t"` for $2/s$, or `{"cubic":[a,b,c,d]}` for $(a+bs+cs^2)/d$ with integer coefficients and $d>0$. Here $s$ is the root of $s^3-2s^2-17s+2$ in $(5,6)$ and the score is $(4+s)/16$. A floating-point JSON number is rejected. For an exact rotation, use $(1-z^2)/(1+z^2)$ and $2z/(1+z^2)$ with a rational $z$.

An optional fourth matrix `basis` specifies an orthonormal basis by its **columns**. The default is the identity. The quick test checks commutation exactly, then the theorem for commuting squares with opposite labels commuting. If neither applies, it fits a commuting pair of lists in this basis. At each coordinate it keeps a diagonal entry of largest magnitude from each list, with ties going to label zero. It compares the resulting loss with the mismatch penalty, without computing a square root. Failure of this test is inconclusive. The perturbation calculation tests whether the fraction of mass on different labels is at least $32\cdot46$ times the relative distance to the diagonal fit. The optimization always uses the original matrices.

These inputs are the reduced variables of the proof. To start directly with players' channels use the [channel and state checker](../strategy/README.md).

## Find and verify a certificate

```sh
python3 -IB checks/transfers search checks/transfers/oblique.json --steps 400 --json |
  python3 -IB checks/transfers verify checks/transfers/oblique.json -
```

The search proposes an upper bound and a witness. It also checks them before emitting JSON. The verifier ignores numerical optimization history and reconstructs everything from the matrices. To use standard input, replace one filename with `-`. Changing the input, including its optional basis or the spelling of a rational, can change its normalized JSON digest.

The upper certificate is a symmetric matrix $D$ for which $I_4\otimes D-HH^\top$ is positive semidefinite. The four components of $H$ are listed in the paper. Its trace bound covers arbitrary finite row spaces. The lower certificate has four square row blocks in $A,B,C,D$ order. The verifier checks the contraction, completes it to an isometry and evaluates the correction with the second and third blocks exchanged. No square root is needed in the completion. The proposal uses a smoothed positive square root and tries a second update when it improves the objective. A finite iteration limit need not give a tight interval. Near singularities rounding can fail, in which case no certificate is accepted. Use small matrices first. Verification eliminates a dense matrix of order $4n$ in exact arithmetic and the bit sizes can grow quickly.

## Reproduce the examples

| Input | What to inspect | Certified maximum of the uncorrected endpoint term divided by $N$ |
| --- | --- | --- |
| [Three-cycle](cycle.json) · [certificate](cycle-check.json) | The input attains the benchmark | $16/(4+2t^2)$ exactly |
| [Two directions of transfer](reverse.json) · [certificate](reverse-check.json) | Half the mass is on differing labels | 3.7582445001 to 3.7582445050 |
| [Noncommuting signs](signs.json) | The signs fail to commute even though the squares commute | The direct comparison suffices |
| [Rotated input](oblique.json) · [certificate](oblique-check.json) | The row bound succeeds beyond the commutation hypotheses | 3.3251425052 to 3.3251428279 |

```sh
python3 -IB checks/transfers/parameters.py
python3 -IB checks/transfers/independent.py
python3 -IB checks/transfers/test_transfer.py -v
python3 -IB checks/transfers/trials.py
```

The first command checks the rational constants and all fifteen coefficients of the three quartic tests. The second verifies the two four-dimensional certificates with independent rational arithmetic. It eliminates in reverse order, uses the Schur complement of the price and assembles the full Gram matrix of the completed rows. The unit tests include the exact three-cycle, a perturbed instance, singular pivots and deliberately changed certificates. The final command searches on 24 fresh inputs and replays the resulting certificates. Only that last command needs NumPy. The numerical proposals in those trials can vary by platform. None of the examples determines the unrestricted optimum.

## Check the trace inequalities

```sh
python3 -IB checks/transfers/sharp.py --digits 12
```

The command encloses the least coefficient of the projection error at $w=0.211$ in the paper’s trace inequality for arbitrary positive semidefinite matrices. At $d$ requested digits the printed interval has width at most $10^{-d}$. The display can use one extra decimal place if the enclosure crosses a grid line. The calculation uses rational arithmetic, integer square roots and a lower bound on the second derivative. The answer concerns the trace inequality. It has no interpretation as a winning probability.

```sh
python3 -IB checks/transfers/overlap.py
```

This verifies the two inequalities for positive contractions in the paper. It checks 36 polynomial signs for each estimate by exact Bernstein coefficients, using at most two bisections per axis. All points of each box are covered. The proof using both singular vector bases explains why the boxes suffice in every finite dimension.

```sh
python3 -IB checks/transfers/effects.py
```

There are two sharp constants when the positive matrix has operator norm at most one.

| Constant | What the program verifies |
| --- | --- |
| $L=0.7824107672\ldots$ | Least coefficient of the projection error at $w=0.211$ under the norm constraint |
| $q_*=0.0652686719\ldots$ | Largest charge compatible with the choice of leakage coefficient in the transfer proof |

The proof supplies an equality example for each constant. The checker encloses the two roots by rational interval arithmetic, then proves the required signs on the full domain. Removing terms at a contact point uses the exact identities derived in the text. An interval containing zero alone would be inconclusive. These thresholds concern the auxiliary inequalities. The unrestricted score is still open.

The exact test uses the proved lower endpoint $0.06526867195879877652888$ for $q_*$ per unit of mismatch. For an approximate fit, the test charges $1/32$ and subtracts 46 times the relative error, in units of $\mathcal L/N$. The program displays the margin in the game comparison, which uses $2\mathcal L/N$ before adding the transpose correction.
