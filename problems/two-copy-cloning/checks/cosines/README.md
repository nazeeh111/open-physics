# Two restrictions on the address measurements

These checks concern the four-projection formulation of the two-copy cloning game. Both comparisons are independent of dimension. The exact unrestricted value remains open.

* In the first comparison the matching address projection preserves each label space on Alice at one mixed test and on Bob at the other. The other two label measurements can be arbitrary. The calculation also covers weights and perturbations.
* In the second comparison each of the four label measurements satisfies a spectral test. For one label write $P$ for its projection and $E$ for the matching address projection. Every eigenvalue of $PEP$ on the range of $P$ must be either one or at most $1/4$. There is no restriction on multiplicities. This test allows a nonzero commutator at every label.

Under either hypothesis the uniform maximum is $\tau/16$, where $\tau$ is the largest root of $z^3-14z^2+47z-26$. Each proof uses the common endpoint normalization in the paper. These are sufficient conditions on the specified representation of the game.

## Reproduce the exact comparisons

Run from this directory. Python 3.11 or newer and Node.js with BigInt support suffice for the exact checks. No optimizer is involved.

```sh
python3 -IB crossed.py
python3 -IB check.py
node replay.mjs
python3 -IB negative.py
```

The first program expands 19 polynomial identities and tests shifted coefficients, the small cells and the error constants. The two middle programs separately build the second comparison. Both check 357 coefficients using 112 equalities and 18 positive semidefinite multipliers. Their ranks sum to 118. The remaining 29 directions are exact zeros. The final program rejects an indefinite matrix with a negative pivot, one with a zero pivot and a nonzero row, and a positive diagonal change to each multiplier in turn.

## Inspect the certificate

Let $s=\tau-4$ and $t=2/s$. The first eighteen lines of [multipliers.txt](multipliers.txt) encode symmetric matrices by lower triangles, read along rows. Each line begins with a positive common denominator. Each subsequent triple $(a,b,c)$ stands for $(a+bt+ct^2)$ divided by that denominator. The last line gives the equality multipliers. The scalar product uses both triangles of a symmetric matrix.

The symbols in [blocks.py](blocks.py) are entries of real Gram matrices. The order of the types is always outer then inner. For $X$ the outer address is Alice's. For $Y$ it is Bob's. Each part of a label is indexed by 0 for the common space and 1 for its orthogonal complement inside the label.

| Matrix numbers starting at 1 | Orders | Source |
| --- | --- | --- |
| 1–6 | 10, 7, 1, 10, 7, 1 | Sums and contrasts for $D-B$ and $D+B$ |
| 7–9 | 1, 1, 1 | Scalar angle inequalities |
| 10–14 | 6, 3, 9, 12, 3 | Cell Gram matrices and two angle comparisons |
| 15–18 | 23, 17, 19, 16 | Two complementary projections for each private coordinate test |

[check.py](check.py) uses rational Schur complements in the basis $1,t,t^2$. At a zero pivot the remaining row must vanish. It isolates $t$ in $(0.38,0.39)$. [replay.mjs](replay.mjs) uses integer arithmetic modulo $s^3-2s^2-17s+2$, independently enumerates the symbols and computes the coefficients of $\det(I+zM)$. They are nonnegative exactly when the real symmetric matrix $M$ is positive semidefinite. A negative eigenvalue would give a positive real root. Integer comparisons isolate $s$ in $(5,6)$.

## Check the map from records

The following additional tests use NumPy. They evaluate concrete inputs and are separate from the exact proofs.

```sh
python3 -IB crossed_test.py
python3 -IB physical.py
```

The first test includes four attaining examples, 128 crossed cases and 192 cases checked in both orientations. Of those 192, 48 use zero rotation and 144 rotate the two designated measurements. The free measurements are sampled independently. The second tests the Bell-row normalization, the signs, all equalities and the matrix comparison on 21 pairs of records with four orientations each. The cases outside the hypotheses illustrate that some angle terms can be negative.

The code is a verification of the finite calculations. The argument assigning the physical records to those calculations is given in the accompanying manuscript.
