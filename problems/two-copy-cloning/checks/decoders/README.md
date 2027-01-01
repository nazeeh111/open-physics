# Which probabilities can this strategy attain?

[Optimal states and responses for a two-copy quantum cloning strategy](../../paper/decoders.pdf) proves the cycle and fixed-state results. These tools work in the original two-qubit game. They also compare a second strategy that sends the same decoded qudit to the requested position on either mixed question.

The unrestricted value with all four questions equally likely is **open**. Optimizing a family provides an achievable score. Even proving that each of two choices is optimal when the other is fixed leaves a joint optimization. Section 8 of the paper gives an exact example where the distinction changes the answer.

## Start with your question probabilities

Use Python 3.10 or newer from the [problem directory](../../). No downloads or external packages are needed. The programs write to standard output.

```sh
python3 -IB checks/decoders weights
python3 -IB checks/decoders weights 3 9 7 5 --digits 14
python3 -IB checks/decoders weights 0.25 1/3 5 6 --dimension 3
```

The order is **00, 01, 10, 11**. Give four nonnegative probabilities or relative weights, with a positive sum. The program normalizes them. The default is uniform. A decimal or fraction is read exactly. Give each weight in at most 100 characters, without exponents. The precision can be 1 to 50 decimal places.

| Weights in that order | Cycle value | Reuse value |
| --- | ---: | ---: |
| 1, 1, 1, 1 | 0.57481515620563 | 0.57019410160110 |
| 3, 9, 7, 5 | 0.61237995739811 | 0.61438605499052 |
| 1, 2, 2, 1 | 0.60685095606583 | 0.60840721950568 |
| 1, 1, 1, 0 | 0.64179684322636 | 0.64656420692863 |

Each table entry is the lower endpoint of an interval of width $10^{-14}$. With a wire dimension above two, only reuse is evaluated. For a zero question weight its value is the unrestricted optimum by the [three-question result](../../paper/faces.pdf). For general weights the two lines compare only the two listed families.

## Export and verify a witness

```sh
python3 -IB checks/decoders weights 3 9 7 5 --json |
    python3 -IB checks/decoders verify -
```

To retain a certificate, save the JSON output of the first command to a new file. Pass its path to `verify` in place of `-`. The file records the four weights, dimension, precision, integer endpoints on a decimal grid and coefficients of a physical state. The verifier checks the instance in the file. Compare its printed question weights with your intended instance.

A line of the form $(l,u]$ for a family means a supplied state scores strictly more than $l$, and the best possible score for those decoders is at most $u$. The closed interval on the witness line encloses the actual score of that state. If the two family intervals overlap, increase the precision or keep the ordering undecided.

### Reading the coefficients

Take the indicated linear combination of the following accepted vectors, then divide by its norm. A common multiplier on **all** columns is harmless. Normalizing the columns separately would change the meaning of the coefficients.

* For the cycle, use equations (2)–(5) of the paper, with the identity at slot 3. The labels `L`, `R`, `X01`, `X2`, `Y01`, `Y2` are the six columns in order **before** division by $\sqrt2$. The horizontal pair 01 in a label here denotes the sum of slots zero and one.
* For reuse in dimension $d$, each player has three qudits. Decode a common digit on the mixed questions. The two embeddings on Alice are $V_0|r\rangle=|r\rangle_1\Phi_{23}$ and $V_1|r\rangle=|r\rangle_2\Phi_{13}$, where $\Phi$ is a normalized Bell vector. Bob exchanges 1 and 2 in these definitions. Their overlap is $I/d$. The decoder sends either embedding to the same digit with a residual unit vector $u_i$ for embedding $i$, where $\langle u_0,u_1\rangle=1/d$. Complete the isometry arbitrarily. At each endpoint return the first two qudits.
* The column `Li` inserts both referee Bell pairs on Alice's two endpoint outputs and pairs her third digit with Bob's digit in embedding $i$. For `Ri` exchange players. The columns `Xij` and `Yij` insert the two mixed Bell pairs on the logical digits in embeddings $i,j$, at questions 01 and 10 respectively. All twelve columns are normalized. The indices label **nonorthogonal** unit vectors. The independent column construction is in [test.py](test.py).

### Why the small matrices are enough

Write $G$ for the Gram matrix of the columns. Let $B$ keep the within-question blocks, each divided by the corresponding probability. Delete questions of weight zero from both matrices when computing the optimum. The ratio for a coefficient vector $c$ is $c^*Gc/(c^*Bc)$. Projecting the normalized sum onto each accepted space gives a physical score at least that ratio by Cauchy–Schwarz.

For the cycle the upper bound is Theorem 2.1. For reuse one can check the dimension reduction directly. Let $X_i(D)$ have mixed index $i$ and free matrix $D$ on the two-dimensional residual span on each side. Write $L(z),R(z)$ with free embedding vector $z$. Contracting Bell pairs gives, on real coordinates with complex-linear extension,

$$
\begin{aligned}
 \Pi_L R(z)&=L(z)/d^2, &
 \Pi_{X_i}X_{1-i}(D)&=X_i(D)/d,\\
 \Pi_L X_i(D)&=L(D^\top u_i)/d, &
 \Pi_{X_i}L(z)&=X_i(u_i z^\top)/d .
\end{aligned}
$$

The $R$ identities exchange the factors. For the last formula, contract Bob's Bell pair first. The free digit paired with Alice's third qudit then matches the other referee digit, so Alice already lies in embedding $i$. This proves closure for all choices of unused columns. In the full four-insertion Gram test, elimination of the mixed inputs gives two endpoint diagonal deductions bounded by $d^2\operatorname{tr}(SG_0)$ and a cross deduction bounded in norm by $d^2\lambda_{\max}(\sqrt S G_0\sqrt S)$, where $G_0$ has ones on the diagonal and $1/d$ off it. Here $s_i=d^2(w/q_i-1)$ at trial value $w$ for mixed question weights $q_i$, and

$$
 S=\frac{1}{s_0s_1-d^2}
 \begin{pmatrix}s_1&d\\d&s_0\end{pmatrix}.
$$

Indeed the two local endpoint contractions, scaled by $d$, are a vertical pair $K$ obtained by projecting the isometric image of one residual vector onto two Bell insertions. Thus $KK^*\preceq G_0\otimes I$. Pair the block index with $S$ for the diagonal bound. For the cross term the two local pairs act on different tensor factors, so factoring $S$ into its square roots gives the operator norm bound. Both inequalities are equalities on the displayed columns, with the same endpoint direction chosen as a top eigenvector of $\sum S_{ij}u_i u_j^\top$. Boundary weights follow by continuity. This proves the fixed-decoder upper test even if the rest of the physical space is large.

The program bisects the trial score by exact elimination. It keeps a direction on which $lB-G$ is negative. An independent upper test computes the coefficients of $\det(zI+uB-G)$ by Newton identities. Nonnegative coefficients rule out any positive root, hence any negative eigenvalue of $uB-G$. The verifier also computes the four physical projection probabilities using the within-question metrics.

## Fix a state and test each response

```sh
python3 -IB checks/decoders template 5/13 |
    python3 -IB checks/decoders state -
python3 -IB checks/decoders template 19/20 |
    python3 -IB checks/decoders state -
```

The first example certifies optimality on every question. The second proves that the two endpoint responses can be improved. At 19/20 the endpoint probability increases from about 0.243685 to about 0.255031. This calculation fixes the input, so it does not predict the unrestricted optimum.

To test another state, save the template as a JSON object, change the 22 positive real amplitudes independently and pass the file to `state`. A key such as `"01 01 10"` means referee bits 01, Alice bit 0 with slot 1, and Bob bit 1 with slot 0. Enter amplitudes before squaring. Use exact integer, decimal, or fraction strings of at most 420 characters. The code normalizes the state. All positions in Table 1 must be present. Amplitudes outside the table are zero.

| Result | Meaning for this state |
| --- | --- |
| optimal | The displayed cycle response maximizes this question, even among quantum no-signalling responses. |
| improvable | The endpoint criterion proves a strict gain. The interval encloses its optimal probability. |
| undecided | The displayed lower and upper estimates differ. This alone does not imply a better channel exists. |

The endpoint calculation proposes a point on the simplex in equation (22). Lower and upper bounds then use only integer square roots and rational arithmetic. A slow or degenerate fit can give a wider interval than the display precision. The mixed test uses (26)–(30), including the general estimate when no balanced split is found.

## Reproduce the checks

```sh
python3 -IB checks/decoders/test.py
```

The suite includes all nonempty question supports in dimensions two and three, independent Bell-string counts through dimension five, contractions of signed states, the six-qubit improvement, changes to all 22 amplitudes, and deliberately corrupted certificates. It also tests template and verification round trips through standard input.
