# Exact checks for two movable labels in two-copy quantum cloning

The certificates give the optimal score $\tau/16$ in two classes of strategies. Here $\tau$ is the largest root of $u^3-14u^2+47u-26$. In each class the restriction is on both local inverse responses at question 01. Both responses at 10 are arbitrary. The unrestricted value is still open.

At 01, write each player's physical qubits in tested-first order and append a private bit. Read these three bits as a binary number. There is also a private system of any finite dimension. At the first two labels, inserting bit $i$ gives words $4i$ and $4i+3$, respectively, with arbitrary unitaries on this extra system. The remaining labels have two possible rules.

* **Separate.** The third label uses the pair $(5,2)$, the fourth uses $(1,6)$. Each pair has a unitary matrix of two by two blocks. On the third label only, the off-diagonal blocks have operator norm at most $20/101$.
* **Joint.** A single unitary mixes all four remaining positions. Group the inputs by inserted bit and the outputs into $(5,6)$ and $(2,1)$, in that order. The off-diagonal blocks have norm at most $1/2$. The calculation allows the slightly larger $33500/66989$.

Both players use the same rule. They can choose different unitaries and private dimensions.

## Run the proofs

From the two-copy-cloning directory, run both independent calculations. Only the standard libraries of Python 3.10 or newer and a recent Node.js are needed.

```sh
for rule in separate joint
do
    python3 -IB checks/pairs/check.py "$rule"
    node checks/pairs/replay.mjs "$rule"
done
```

| Check | Separate | Joint |
| --- | ---: | ---: |
| Rows for the squared norm inequality | 980 | 1,348 |
| Rows in each of two additional matrices | 84 | 100 |
| Multipliers | 1,868 | 2,340 |
| Nonzero entries, all three matrices | 12,724 | 20,674 |
| Null vectors, by matrix | 14, 1, 1 | 12, 4, 4 |
| Positive pivots | 1,132 | 1,528 |
| Nonempty groups in the integer calculation | 134 | 135 |
| Largest group after coordinate deletion | 62 | 53 |

The files [separate-multipliers.txt](separate-multipliers.txt) and [joint-multipliers.txt](joint-multipliers.txt) have one coefficient per line. The last four integers $a,b,c,d$ mean $(a+bt+ct^2)/d$ for $t=2/(\tau-4)$. The preceding integers give the type, the local block when needed, and two zero-based indices. Type 0 preserves inner products, type 1 compares partial traces, type 2 uses a reflection, and types 3 and 4 weight two norm inequalities. In [separate-kernel.txt](separate-kernel.txt) and [joint-kernel.txt](joint-kernel.txt), a nonzero integer $h$ gives coefficient 1 at index $|h|-1$ if positive, and $t$ at that index otherwise. Each line gives one vector, with all unlisted coefficients zero.

[check.py](check.py) constructs the rows in the order of the local operations and verifies the null vectors in the cubic field. It deletes the first listed coordinate of each vector. It bounds rounding errors by row sums and checks the shifted principal matrices by fraction-free integer elimination. The verified lower bound on that coordinate subspace is $1/20000000$. The program checks the equality pattern and the Bell rechecks. It also rejects an increase of one in a coefficient from each of eight groups per rule.

[replay.mjs](replay.mjs) uses explicit row tables and a common integer denominator. It drops the last listed coordinate of each null vector and checks the unshifted matrices in reverse order by outward interval elimination with denominator $2^{192}$. The pivot lower bounds exceed $0.0000436$ and $0.0000223$, respectively. Use the first calculation for the quantitative bound.

## Test the correspondence with the game

With NumPy installed, run

```sh
python3 -IB checks/pairs/physical.py separate
python3 -IB checks/pairs/physical.py joint
```

For each rule [physical.py](physical.py) compares the full quadratic form with direct complex response matrices in 24 examples. They include unequal dimensions, eight maximizing examples and 16 controls that exchange the two inserted bits. The test also checks two phased superpositions of maximizers and 12 changes of private coordinates per rule. These are numerical checks on the interpretation of the matrices. The proof uses the exact calculations above.
