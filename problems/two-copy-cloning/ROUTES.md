# What remains to be proved

Write $s=\tau-4$ and use the Bell insertion maps of the [compatibility paper](paper/compatibility.pdf). Order the challenges as $00,11,01,10$. With $I_x$ the isometry for accepting challenge $x$, form $\mathcal G=(4I_x^*I_y)_{x,y}$. Write

```math
\mathcal G-4I=\begin{pmatrix}E&B^*\\B&M\end{pmatrix}.
```

The endpoint block $E$ exchanges the first two summands after the canonical identification. The mixed block satisfies $\|M\|\le2$. The exact remaining inequality for the conjectured upper bound is

```math
E+B^*(sI-M)^{-1}B\ \preceq\ sI.
```

It must hold for every pair of finite private spaces and every choice of the four relevant mixed response unitaries. This is equivalent to the statement of the upper bound by a Schur complement. A strict violation at one set of gates would yield a strategy above the cubic score by taking a top eigenvector.

## An exact obstruction

Section 5 of the paper majorizes the inverse by a polynomial. Put $D_s=(s-2)(s+1)^2$ and $J_s(x)=s^2-3+sx+x^2$. Then

```math
\frac{J_s(x)}{D_s}-\frac{1}{s-x}
=\frac{(2-x)(x+1)^2}{D_s(s-x)}\ge0,\qquad -2\le x\le 2.
```

The polynomial suffices under the four commutations. In general the following two strict inequalities hold **for the same four gates** in [hermite.json](checks/hermite.json), with the nonzero endpoint vector $v$ in that file.

```math
\frac{v^*(E+B^*J_s(M)B/D_s)v}{v^*v} > 5.201 > s,
\qquad \mathcal G-4I \prec 5.18 I < sI.
```

The first inequality rules out this polynomial replacement in a proof for arbitrary gates. The second makes clear why the example gives no better strategy.

Run `python3 -IB checks/hermite.py`. Each gate is $(20I+K)^{-1}(20I-K)\operatorname{diag}(d)$ with $K$ skew, its strict upper triangle stored in row order and $d$ a sign vector. The program checks orthogonality and forms all 64 injection columns multiplied by a common integer. It brackets $s$ between $5.19704$ and $5.19705$ by exact signs. For $u=Bv$ it lower-bounds $(s^2-3)\|u\|^2+s\langle u,Mu\rangle+\|Mu\|^2$ and upper-bounds its positive denominator. For the second claim it encloses successive Schur complements of $5.18 I-(\mathcal G-4I)$ by rounding the lower and upper endpoints outwards in units of $2^{-160}$. Each pivot interval is strictly positive. A separate elimination by exact leading minors gave the same result.

## Other tests and limits

- The comparison matrix for the original upper bound optimizes overlaps separately. It loses the relationship between the two mixed challenges and the two endpoint challenges. Even the largest allowed mixed overlap can occur in this game.
- Replacing the endpoint inverse by a scalar and bounding the two endpoint sums separately loses information about the directions of the vectors. A search with one private qubit on each side gave a value above $s$ for that relaxed form. The actual score stayed below the cubic score.
- Local searches starting from the permutation gates, including perturbations on unused columns and extensions with another private qubit, found no improving direction. Such tests do not certify global optimality.
- Gram relaxations using just the Bell projections or only short words were weaker than the final integer certificate. Positive numerical eigenvalues or nearly feasible numerical optimizers are insufficient to justify an upper bound. Only the rational calculation in [the verifier](certificate/verify.py) is used for the unrestricted result.
- The compatible proof controls the action of four single-test products. The vanishing of these commutators for an explicit strategy says nothing about commutation for an arbitrary maximizing sequence. Encouraging numerical behaviour is insufficient to remove this hypothesis.

## What address pairing buys

The [block-permutation argument](paper/blocks.pdf) uses the fact that changing one logical bit transports an entire column of four vector entries by the same unitary. This cancels the positive part of a difference of squared norms, even across different private labels. Applied to the local inequality, the cancellation yields the cubic score with a spectral gap off the specified patterns. This proof is independent of the four Bell commutations.

- A purely quadratic version with the same coefficients fails. Section 3.3 gives an eight-entry vector with value $1734+248s-112s^2<-2$ before the positive parts add $8$. This tests the local inequality, without requiring the vector to be a legal strategy. The [checker](checks/blocks.py) proves the corrected bound, including the gap, on all $65{,}536$ pairs of tables.
- Keeping a single player's address table while relaxing the other player's unitary to scalar marginal constraints left a numerical gap. Experiments with several positive parts of conditional masses did not close it. This does not give a better strategy or an impossibility theorem for other corrections.
- Arbitrary unitaries can distribute one logical address over several physical addresses. Equality of column norms in aggregate does not imply cancellation of the sum of positive parts. The quadratic estimate near block permutations does not show that near-optimal responses are close to that class.
