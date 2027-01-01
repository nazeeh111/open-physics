# Bounding entanglement on bonds that were never measured

Four spins lie around a square. A lab tests whether the two horizontal pairs both pass their entangled-state tests. On another copy, it tests the two vertical pairs. Can the two **diagonal** pairs have as much entanglement as a side?

**Two coincidence probabilities give a sharp ceiling on each unmeasured diagonal. The ceiling can be attained on both at once.** The result applies to the actual reduced states of the pairs. No spin averaging, rotational symmetry of the state, exchange Hamiltonian or four-spin purity is needed. Even the maximally entangled targets of different bond analyzers may have independent local spin axes. The two settings must concern one four-qubit state.

[Calculator](../quantum_ruler/order.py) · [Independent matrix checks](../tests/test_order.py) · [Three-setting design](../examples/order.json) · [Replayed report](../reports/order.json) · [Ge source and limitations](valence.md)

## What this would tell us in germanium

For the horizontal-start ramp in [Wang et al.](https://arxiv.org/html/2208.11505), take the printed means 0.78 and 0.66 and subtract the same hypothetical absolute error from each. Concurrence is a two-qubit entanglement measure between 0 and 1. The last column compares the weakest of four sides with the stronger of two diagonals.

| Error per mean | Each horizontal at least | Each vertical at least | Each diagonal at most | Guaranteed advantage of every side |
|---:|---:|---:|---:|---:|
| 0, centers alone | 0.56 | 0.32 | 0.041206 | 0.278794 |
| 0.02 | 0.52 | 0.28 | 0.163044 | 0.116956 |
| 0.03 | 0.50 | 0.26 | 0.214008 | 0.045992 |
| 0.05 | 0.46 | 0.22 | 0.303414 | No strict order forced |

The ordering ceases to be compulsory at a debit between **0.036853289216 and 0.036853289217** per mean. The corresponding boundary for the other initialization is between 0.014221636271 and 0.014221636272. Above each boundary we can give a state meeting both lower limits in which a diagonal ties or beats a side. These are thresholds for the specified two lower limits. Upper limits or additional measurements can change the problem.

The errors must cover finite statistics, calibration, state transfer and assignment together. In particular the vertical labels in Supplement S7 require the [S9 interpretation](valence.md#which-data-enter). Separate state preparations can mimic both large probabilities. The source does not establish the required simultaneous bounds. This analysis uses printed means and reports sensitivity, with no confidence level assigned.

### A test for a reversal

On a **second** preparation, measure the joint diagonal projection only. A calibrated probability strictly above 0.75 forces both diagonals to beat all four sides on that preparation. This threshold is exact. A single measurement direction suffices here because the high joint probability both raises the two tested pairs' minimum entanglement and limits the four cross-pair states.

In the [worked design](../examples/order.json), use initial floors 0.75 and 0.63, then a hypothetical later diagonal floor of 0.77. Each side initially leads both diagonals by at least 0.04599. Afterwards both diagonals lead every side by at least 0.08109. Each diagonal must gain at least 0.32599 in concurrence. Each horizontal pair must lose at least 0.04109. The sign of the change on each vertical pair remains open. This compares two preparations. The inequalities do not track a conserved quantity flowing along a particular path.

A diagonal joint test could be made through an independently calibrated site exchange and a side assay, as detailed in the [three-matching consistency test](routing.md). Characterize the combined effect, including any state change during the added operation. The proposed 0.77 is **unmeasured**. The pulse means 0.13 and 0.21, treated as exact on consistent axes, would limit the diagonal probability to about 0.67046. With 0.03 on both means, the compatible upper limit rises to about 0.79192. Do not attach older side means to a new pulse without a transfer test.

## The theorem

Use cyclic labels 1 through 4. Write $X$ for the product of two normalized maximally entangled vectors on 12 and 34. Define $Y$ likewise on 14 and 23. For one four-qubit state let $P,Q$ be lower bounds on the two joint probabilities, putting the larger first by relabeling. All cuts and pairs below refer to the physical spins. The state can be mixed and correlated with other degrees of freedom. Only its four-spin reduction is needed.

The floors must belong to $[0,1]$. If $P>3/4$ require
$$
 \sqrt Q\le(\sqrt P+\sqrt{3(1-P)})/2.
$$
Otherwise there is no extra condition. This is the [two-projection compatibility test](cover.md#from-one-direction-to-the-exact-weight). Any incompatible result rejects the proposed inputs.

Let $C_{ij}$ denote the concurrence of pair $ij$, $[a]_+=\max(0,a)$ and
$$
 x=\sqrt P,\qquad y=\sqrt Q,\qquad y_*=\tfrac12(x+\sqrt{(1-P)/3}).
$$
Then **each** diagonal satisfies $C_{13}, C_{24}\le M(P,Q)$ with
$$
 M(P,Q)=
 \begin{cases}
  1 & P\le1/4,\\
  [1/2-P+\sqrt{3P(1-P)}]_+ & P>1/4,\ y<y_*,\\
  [2G^2-1]_+ & P>1/4,\ y\ge y_*,
 \end{cases}
 \qquad G=\frac{x+y+\sqrt{6-8(P+Q-xy)}}{3}.
$$
The radicand in $G$ is required only in its own branch. The bound is sharp when the target frames are unknown. The same sharp bound holds for ordinary singlets on every measured bond. Known incompatible local frames can give a stricter ceiling.

Each tested pair individually has concurrence at least $[2P-1]_+$ or $[2Q-1]_+$ for its own direction. For every compatible input, the sharp minimum of
$$
 \min_{\rm side} C_{ij}-\max_{\rm diagonal} C_{ij}
$$
equals $[2Q-1]_+-M(P,Q)$. For **all** compatible floors, strict dominance of every side is forced exactly when
$$
 \boxed{\ Q>1/2,\qquad 3P+4Q-2>4\sqrt{PQ}\ }.
$$
For example, equal floors strictly above $2/3$ suffice. At $P=Q=2/3$ a tie can be realized.

## Proof

### Concurrence and a family of witnesses

We give the reduction to keep track of a subtle point. An upper bound on the largest overlap with a maximally entangled state usually does **not** bound concurrence by twice that overlap minus one. Nonunitary local filters must be controlled.

For an unnormalized two-qubit state use the homogeneous extension of concurrence. On a pure vector with coefficient matrix $B$ it is $2|\det B|$. On a mixture take the infimum over decompositions of the sum of these values. It is therefore invariant under determinant-one local filters acting without renormalization. For a maximally entangled vector $u$, the witness $I-2P_u$ gives $-\langle I-2P_u\rangle\le C$. This follows from the two Schmidt coefficients on pure states, then by taking the convex roof. In particular a joint product projection lower-bounds the probability of each individual edge, proving the two side lower limits.

For full-rank states, take determinant-one filters minimizing the trace of the filtered state. A minimum exists because the least eigenvalue of the input is positive and bounds that trace below by a positive constant times the product of squared Frobenius norms of the filters. Varying either filter by an exponential of an arbitrary traceless Hermitian matrix shows that both filtered marginals are multiples of the identity. Local rotations diagonalize the real spin correlation matrix by a signed singular value decomposition. This makes the state Bell diagonal. The [Wootters formula](https://arxiv.org/abs/quant-ph/9709029) on this state is twice its largest Bell weight minus its trace, clipped at zero. Pulling the optimal Bell witness back through the filters attains its concurrence. This is the local-filter normal form approach of [Verstraete, Dehaene and De Moor](https://arxiv.org/abs/quant-ph/0011111), also related to their [variational description](https://arxiv.org/abs/quant-ph/0108043).

Choose the optimal Bell vector to be the singlet by absorbing rotations into the filters. Its witness is the exchange operator $F$. For filters $A,B$ the pulled-back operator is $(A^\dagger B\otimes B^\dagger A)F$. Taking a singular value decomposition of $A^\dagger B$ shows that in some local bases the witness has the form
$$
 W=\begin{pmatrix}
 z&0&0&0\\
 0&0&1&0\\
 0&1&0&0\\
 0&0&0&1/z
 \end{pmatrix},\qquad z>0.
$$
Consequently it suffices to bound $-\langle W\rangle$ for every choice of bases and $z$. Rank-deficient reductions follow by mixing the full four-spin state with a vanishing amount of white noise and using continuity of the formula and of the probability bounds. One may lower the two floors by the same vanishing mixing fraction.

### How the unmeasured pair constrains both observations

Put the retained diagonal 13 on one side and 24 on the other. In this grouping both $X$ and $Y$ are maximally entangled in dimension four. The coefficient matrix of one is a tensor product of two unitaries divided by 2. The other's column order is exchanged. Their cross term after tracing out 24 is therefore $(U\otimes V)F/4$ with unitary $U,V$. This form persists under arbitrary choices of basis on 13 and works equally well when retaining 24.

Take $t>1$, set $R=(tI+W)^{-1}$, $u=1/(t-1)$ and $v=1/(t+1)$. We suppress the identity on the discarded pair. We claim
$$
 \langle X|R|X\rangle=\langle Y|R|Y\rangle\le (u+3v)/4,\qquad
 |\langle X|R|Y\rangle|\le (u+v)/4. \tag{1}
$$
Indeed the two outer diagonal entries of $R$ are $r=1/(t+z)$ and $s=1/(t+1/z)$. They sum to at most $2v$ since $z+1/z\ge2$ and $t>1$. The central two-by-two block has diagonal $(u+v)/2$ and off-diagonal $(v-u)/2$. The first inequality follows by taking a quarter of the trace.

For the second, let $\alpha,\beta$ be the absolute diagonal entries of the two local unitaries, equal in each matrix. Their off-diagonal entries have absolute values $\sqrt{1-\alpha^2},\sqrt{1-\beta^2}$. Expanding the trace and bounding each term gives
$$
 4|\langle X|R|Y\rangle|
 \le (r+s+u-v)\alpha\beta+(u+v)\sqrt{(1-\alpha^2)(1-\beta^2)}
 \le u+v .
$$
This is the step that permits independent analyzers. Replacing the cross term by a general matrix norm loses the improvement from the second observation.

For any nonnegative $a,b$, contract a purification against $X,Y$. The two remaining vectors have lengths at least $x,y$. Choose a unit vector along each, with arbitrary choice at length zero. The sum of the two target vectors tensored with these unit vectors and weighted by $a,b$ has overlap at least $ax+by$ with the purification. Cauchy–Schwarz with $tI+W$ and its inverse, then (1), yields
$$
 -\langle W\rangle\le t-\frac{(ax+by)^2}{(a,b)K(a,b)^T},\qquad
 K=\frac14\begin{pmatrix}u+3v&u+v\\u+v&u+3v\end{pmatrix}. \tag{2}
$$
All inequalities apply to the common input without constraining its environment.

### Choosing the witness bounds

For $P\le1/4$ the trivial ceiling 1 suffices. For $1/4<P<1$, using only $a=1,b=0$ in (2) gives
$$
 -\langle W\rangle\le t-\frac{4P}{u+3v}.
$$
Minimization over $t>1$ gives $1/2-P+\sqrt{3P(1-P)}$, attained at $t=(1+\sqrt{3P/(1-P)})/2$. This proves the single-floor branch. The endpoint $P=1$ forces the first target itself, with both diagonal pairs maximally mixed. This settles every compatible $Q$ at that endpoint.

For $1/4<P<1$ and $y\ge y_*$ define
$$
 A=x-y,\qquad B=(x+y)/3,\qquad
 E=1-A^2-3B^2,\qquad h=\sqrt{E/6}.
$$
Here $E$ is the remaining probability after the minimum-norm projection onto the two singlets for aligned targets. It is nonnegative. In fact $y\ge y_*\ge x/2$ and the compatibility inequality gives the upper allowed $y$. Also $B-A\ge h$, obtained by checking the sign and then squaring, which reduces to $2y-x\ge\sqrt{(1-P)/3}$.

Choose $t=(1+2B/h)/3$ when $h>0$, with the limit $t\to\infty$ when $h=0$. For $P>1/4$ this gives $t>1$. The vector $K^{-1}(x,y)^T$ is nonnegative because $y/x\ge(u+v)/(u+3v)=t/(2t-1)$, exactly the condition $B-A\ge h$. Use its entries for $a,b$. The right side of (2) becomes
$$
 t-\frac{(x-y)^2}{v}-\frac{(x+y)^2}{u+2v}
 =2(B+2h)^2-1=2G^2-1.
$$
The equality involving $2G^2-1$ uses the selected $t$ or its limit. Clipping at zero proves the stated ceiling for every local filter.

### Constructing a state that attains all the needed extremes

Use aligned singlets with $X,Y$ of inner product $1/2$. Let $D=X-Y$ and $S=(X+Y)/\sqrt3$ as in the [four-spin basis](valence.md#if-the-spin-axes-are-consistent). If $P\le1/4$, $D$ alone realizes two maximally entangled diagonals. For $P>1/4$ replace $y$ by $\max(y,y_*)$ for the following construction. It is still compatible and no larger than $x$. At $y=y_*$ the two formulas for the maximum coincide.

On the diagonal cut $D$ is a singlet times a singlet. $S$ is the spin-zero combination of two triplets. Expand $\sqrt3 S=T_1+T_2+T_3$ in three mutually orthogonal products of triplet Bell vectors, with phases chosen for that sum. For instance in the ordered pairs 13 and 24 one can use the products of identical $(|00\rangle\pm|11\rangle)/\sqrt2$ and $(|01\rangle+|10\rangle)/\sqrt2$ with the appropriate signs. Then take
$$
 \psi=A D+(B+2h)T_1+(B-h)(T_2+T_3).
$$
Its norm is one. Its overlaps with $X,Y$ are $x,y$ since the added term proportional to $h$ is orthogonal to both singlets. On each diagonal the Bell probabilities are $A^2,(B+2h)^2,(B-h)^2,(B-h)^2$. Since $B\ge A+h$, the largest is $(B+2h)^2$. This proves simultaneous sharpness.

Each Bell product above is invariant under the same Pauli matrix acting on all four sites. Thus every two-spin reduction is Bell diagonal. To see the exact side probabilities, note that any product of identical triplet Bell vectors is symmetric under exchange of the two triplets. Its total spin is zero or two. The combination $2T_1-T_2-T_3$ is orthogonal to the spin-zero space, hence entirely spin two. A state with exactly one singlet in any matching has spin one. Therefore the singlet probability on each side equals the corresponding joint probability. For smaller singlet probabilities one must also exclude a triplet Bell weight above one half.

For that step, rewrite the constructed vector as
$$
 (B+A-h)X+(B-A-h)Y+3hT_1.
$$
In the horizontal Bell product basis, $Y$ and $T_1$ each have four nonzero real coefficients of magnitude $1/2$ on identical Bell pairs. This follows by expanding the two crossed Bell products, or by the two common Pauli symmetries and maximal entanglement on the horizontal cut. Their singlet coefficients agree, and their overlap $1/2$ means just one of the three remaining signs disagrees. The three triplet weights of each horizontal pair are consequently
$$
 (U-4h)^2/4,\quad (U+2h)^2/4,\quad (U+2h)^2/4,\qquad U=B-A .
$$
For the vertical pair use $U=B+A$. In both cases $h\le U\le1$ since $B-A\ge h$ and $2y\ge x$. Also $y_*\ge1/2$ on $1/2\le x\le1$, so $B\ge1/3$ and $3h\le1$. Thus the first weight is at most $1/4$ and the other two, being equal, are at most $1/2$ each. A raised second amplitude $y_*$ has square at most $1/3$ and hence gives zero concurrence in that direction, as required for a slack floor. For $P\le1/4$ the diagonal singlets already give four separable sides. All four side concurrence floors and both diagonal maxima are attained at the same time.

### Exact ordering thresholds

When $Q>1/2$, both floors are active since $y_*\le1/\sqrt3$. Strict ordering is equivalent to $G<\sqrt Q$, or $\sqrt{6-8(P+Q-xy)}<2y-x$. Squaring with positive right side gives the boxed ordering test.

If $Q\le1/4$, the stronger covering alone fits and the weaker side pairs have zero concurrence. For $1/4<Q\le1/2$, choose a spin-zero pure state with weaker covering probability $Q$ and stronger probability $(\sqrt Q+\sqrt{3(1-Q)})^2/4$. This is attained by aligning the remaining amplitude with the component of the stronger target orthogonal to the weaker one. Compatibility guarantees that it meets the stronger floor. Each weaker pair is invariant under common rotations, has singlet probability $Q$ and is separable. Thus strict ordering cannot be forced.

For the later diagonal floor $Z$, each measured pair has concurrence at least $[2Z-1]_+$. Relabeling the theorem gives the ceiling $M(Z,0)$ on each other pair. The gap $[2Z-1]_+-M(Z,0)$ is sharp. Put $Z'=\max(Z,1/4)$ and take $\sqrt{Z'}D+\sqrt{1-Z'}S$, with the sign convention above. This gives diagonal probability $Z'$ and one side probability $(\sqrt{Z'}+\sqrt{3(1-Z')})^2/4$ with all pairs invariant under common rotations. The gap is positive exactly above $3/4$. The state at $Z=3/4$ also precludes strict ordering from any weaker floor.

## Running the test

```sh
python3 -S -m quantum_ruler order --horizontal .78 --vertical .66
python3 -S -m quantum_ruler order --horizontal .75 --vertical .63 --after-diagonal .77
python3 -S -m quantum_ruler verify examples/order.json reports/order.json
python -m unittest tests.test_order -v
```

In `qr-order/1`, label the four sites cyclically with the first edge horizontal. Each joint event is a product of maximally entangled vector tests. A measured lower bound $l$, false positive cap $f$ and additional probability debit $e$ enter as $\max(0,(l-f)/(1-f)-e)$ under the [effect contract](cover.md#run-it). Specify zero for an unused term. The two initial tests may be on different copies or interleaved trials drawn from the same ensemble. Varying readout selection, uncorrected postselection or uncontrolled exchange during the assay can defeat this interpretation.

The [implementation](../quantum_ruler/order.py) uses rational ordering decisions and outward integer square-root enclosures for displayed limits. The number labeled `maximum_bracket` encloses the sharp maximum over all compatible inputs. It is **not** a lower limit on the diagonal concurrence of the experimental state. The direct matrix tests trace out each complementary pair and compute the full two-qubit concurrence independently. They include arbitrary analyzer frames, nonunitary filtering, the attaining family and equality cases. This is a derivation for the stated model, without a priority claim.
