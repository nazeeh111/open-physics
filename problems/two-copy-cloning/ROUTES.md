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

The [signed upper bound](paper/orbits.pdf) leaves less than $0.000074502616$ above the strategy. The most recent tightening removed about $0.00735\%$ of the preceding gap. The exact arithmetic makes that small improvement rigorous. Its size gives little reason to expect that repeating the same calculation will close the gap.

**What would reopen the global question?** A strict violation of the displayed inequality on concrete gates is enough to disprove optimality of the cycle. A proof in the other direction must cover arbitrary private dimension. A promising step would control the two mixed responses together while retaining orthogonality of all their spectral directions. Another would bound the contribution of a distant summand in terms of its actual state weight, with no additive error left at the conjectured optimum. A small operator-norm perturbation of the entire gate is a stronger hypothesis.

**What is settled locally?** [Peng’s uniform neighborhood](https://gist.github.com/Magicalliuning/afd024fd2f3d2abec8305a1c1331afad/dc43766e50eacdbd1d322b3412367357d83b2ac0) already excludes a gain for Bob’s full gate pair sufficiently close to the cycle. The [fourth-order formula](paper/fourth.pdf) gives the leading loss along the specified rotations at each fixed multiplicity, including the cost of an unused label. Neither result places every near-optimal pair in that neighborhood.

## Why bounding one eigenvector at a time fails

In the [symmetric record comparison](paper/levels.pdf), take private dimension one. Put $t=2/s$ and $d=8/(s-1)$. In an orthonormal basis $a,b,c,e$ of $\mathbb R^4$, use $e_\pm=(a\pm b)/\sqrt2$ and $f_\pm=(a\pm c)/\sqrt2$. These occupy the first two and last two labels respectively, so the four cross signs are positive. Write $[v]=vv^\top$. Use the first list $X_+=[e_+]+t[c]$, $X_-=[e_-]$ and zero elsewhere. Thus $A=\sum e_i^\top X_i=\sqrt2\,a^\top$.

Here the private transpose changes nothing. The part of the comparison independent of the second list is $-b_X=-s(2+t^2)+2d$. On an orthonormal eigenbasis of the second list, an eigenvalue $y$ in direction $u$ with label $j=\pm$ contributes

```math
2y u^\top Z_j u-y^2u^\top D_j u,\quad
Z_j=2(X_++X_-)+\tfrac d2(f_j A+A^\top f_j^\top),\quad D_j=sI-d[f_j].
```

The maximum over $y$ is $g_j(u)=(u^\top Z_j u)^2/(u^\top D_j u)$. A single symmetric matrix $G$ with trace at most $b_X$ and $u^\top G u\ge g_j(u)$ for every unit $u$ and both labels would prove this comparison by summing over the eigenbasis.

Such a matrix cannot exist. Set $u_\pm(p,q)=(pa\pm qc)/\sqrt{p^2+q^2}$ and $h=4141/208181$. Use the two directions $u_\pm(1,9)$ with weight $h$, both $u_\pm(51,50)$ with weight $1-h$, and $b,e$ with weight one. Their weighted outer products sum to $I$. Thus the weighted sum of the proposed quadratic bounds must equal the trace of $G$. Yet the weighted sum of the six payoffs, using matching signs, exceeds $b_X$ by more than $472/10^6$.

Run `python3 -IB checks/frame.py` to check the basis signs, all entries of the identity and the strict inequality in the cubic field. These six vectors cannot form an orthonormal basis of four-dimensional space. The excess rules out this proof method and supplies no strategy.

## An exact obstruction

Section 5 of the [compatibility paper](paper/compatibility.pdf) majorizes the inverse by a polynomial. Put $D_s=(s-2)(s+1)^2$ and $J_s(x)=s^2-3+sx+x^2$. Then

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
- Gram relaxations using just the Bell projections or only short words were weaker than the final integer certificate. Positive numerical eigenvalues or nearly feasible numerical optimizers are insufficient to justify an upper bound. The current [variational certificate](certificate/variational.py) and the earlier [Gram certificate](certificate/verify.py) are checked separately in exact arithmetic.
- The compatible proof controls the action of four single-test products. The vanishing of these commutators for an explicit strategy says nothing about commutation for an arbitrary maximizing sequence. Encouraging numerical behaviour is insufficient to remove this hypothesis.

## What address pairing buys

The [block-permutation argument](paper/blocks.pdf) uses the fact that changing one logical bit transports an entire column of four vector entries by the same unitary. This cancels the positive part of a difference of squared norms, even across different private labels. Applied to the local inequality, the cancellation yields the cubic score with a spectral gap off the specified patterns. This proof is independent of the four Bell commutations.

- A purely quadratic version with the same coefficients fails. Section 3.3 gives an eight-entry vector with value $1734+248s-112s^2<-2$ before the positive parts add $8$. This tests the local inequality, without requiring the vector to be a legal strategy. The [checker](checks/blocks.py) proves the corrected bound, including the gap, on all $65{,}536$ pairs of tables.
- Keeping a single player's address table while relaxing the other player's unitary to scalar marginal constraints left a numerical gap. Experiments with several positive parts of conditional masses did not close it. This does not give a better strategy or an impossibility theorem for other corrections.
- Arbitrary unitaries can distribute one logical address over several physical addresses. Equality of column norms in aggregate does not imply cancellation of the sum of positive parts. The quadratic estimate near block permutations does not show that near-optimal responses are close to that class.

## Variational and algebraic approaches

For the unrestricted upper bound we used joint variations suggested by [Magicalliuning](https://gist.github.com/Magicalliuning/2e888413f2180e41f4529c9c96f147dc/481af588ebe3726710d0e48082cae8b3b1624d73). The longer word set starts with four families from that proof and adds 250 more. We tested candidate rows against a numerical moment matrix, ranking them by negative directions in Schur complements on the entries already determined. This is a search heuristic. The whole enlarged matrix, the projected squares and the variations must still give a valid coefficient identity. Two exact expansions did so. A sum-of-absolute-values estimate for the remaining coefficients cannot justify rounding the upper bound down to the cubic lower bound.

- Substituting the unknown optimum into a variation would make the certificate depend on its conclusion. Section 5 of the [variational paper](paper/variational.pdf) bounds the sum of squared input increments and compares slopes at a fixed rational parameter. The argument works along a maximizing sequence without finite attainment.
- The [one-player formulation](paper/fixed.pdf) also admits a relaxation by Gram matrices of short products of the cell unitaries. We retained mutual orthogonality of different row labels and of different column labels after summing over the sixteen outcomes. Short paths, even with additional stationarity constraints, left a positive numerical excess at the cubic threshold. These moment candidates need not be physical.
- A cubic refinement of the quadratic resolvent majorant subtracts $(2-x)(x+1)^2/[D_s(s+2)]$. It was still too loose in a numerical search. The certified obstruction above concerns only the original quadratic majorant.
- The [Clifford calculation](paper/clifford.pdf) gives a smaller optimum even with an arbitrary state. Its binary commutation matrices encode exact signs. General local rotations need not preserve any such signs, so the finite table calculation does not cover all decoders.

The [earlier 16-family calculation](https://github.com/nazeeh111/open-physics/tree/316a7e581678211a32a0aeb9cd65d15c51608e38/problems/two-copy-cloning/certificate) gave $0.5751932928084236058707582703$. Enlarging the family of projected directions and varying the relative weights of different increments gave only small changes in exploratory runs. The [previous 57-family calculation](https://github.com/nazeeh111/open-physics/tree/53dcb9b995eac94a48759bdf13fda14748d82fff/problems/two-copy-cloning) stayed above $23/40$. The 173-orbit certificate included the original four families. Its two expansions checked 9,422 equality multipliers before pivot elimination.

## Schmidt spectra and four settings

The [array equivalence](paper/schmidt.pdf) retains both endpoint averages and their squared difference. With Bob's four orthogonal maps and eight output projections fixed, Proposition 4.1 asks for four real symmetric matrices that sum to $sI$ and dominate eight explicit quadratic forms. Any failure at a finite choice would give an improved strategy by Gram factorization. This eliminates one dimension quantifier. The dimension on the fixed side is still unrestricted.

- Keeping just one endpoint bonus with twice its coefficient after averaging the player-swapped copies fails. Section 3.3 gives a rank-one example whose relaxed value exceeds $26/5$ at the cubic parameter. The construction is a test of the relaxation.
- The $28/25$ proof needs a positive matrix in (8). In Schmidt coordinates its quadratic form has coefficients $(\kappa\lambda_i-\lambda_j)(\kappa\lambda_j-\lambda_i)/\kappa$ on the positive support. Outside the permitted ratio interval these coefficients are negative. A universal proof by the same estimate would need compensation for those terms. The actual cubic strategy has two positive sizes in ratio $s/2$.
- We tried conditioning on scalar probabilities for two indices and replacing a pair of mixed inner products by a single one. In general $\operatorname{Tr}(A^2)$ differs from $\operatorname{Tr}(A^\top A)$, even for a real matrix. For the elementary matrix $A=e_1e_2^\top$ the first trace is zero and the second is one. The apparent sharpness of such a numerical relaxation is spurious. The two orders remain separate in the proof.
- The first verifier uses 90 variables for equal coefficients and 218 for the wider ratio. The second constructs the symmetry classes by generators and removes the normalization equations by an independent orthogonal projection. The crucial slice matrix has sign before label. Both certificates fail the second verification when that order is reversed.

## Matrix inequalities at a fixed degree

Polynomial prices are the four multipliers in the fixed-opponent test. Count one letter for each operator $V_j^\top Q_b V_k$, or equivalently for a signed Fourier sum over $b$. There is no need to choose coefficients in advance. Lemma 2.2 of [Polynomial matrix bounds](paper/prices.pdf) proves that if every fixed instance admits degree $m$ prices at a given bound, a common degree $m$ tuple works for all finite instances.

- Fitting quadratic prices to low-dimensional opponents left many feasible samples. The [integer example](checks/quadratic.json.gz) rules out the entire quadratic span all the way up to $s=261/50$, including fits that depend on all entries of the opponent. Its averaged moments agree on quadratic words while the four marginal matrices differ. Substituting the example as a physical strategy would violate the common marginal constraint.
- Agreement on every word of bounded degree gives a compact test. Along increasing degrees its limit is the commuting array problem. No passage from that limit to a sequence of finite tensor-product strategies is justified here.
- Replacing the two mixed inputs by their average components on each side gives a sharp comparison when those components agree on the state and the mean maps are isometries on them. The comparison can lose the cancellation needed for unequal components. Numerical trials with a quadratic correction to the mismatch and with additional computational-basis labels did not prove the unrestricted inequality.

## Tests on the shape of a spectrum

- The [centered moment calculation](paper/schmidt.pdf#page=12) uses separate polynomial weights for the two indices of a matrix entry. The two first-degree terms in the large Gram matrix are ordered by column, then row. Their coefficients cannot in general be interchanged. The case with no ratio constraint centers on the mean and retains the squared deviation in the score bound.
- A ratio test can discard useful information when a single coefficient is tiny. For each possible cutoff, [Theorem 8.1](paper/schmidt.pdf#page=15) measures the spread of the retained coefficients and charges the omitted squared mass. Removing this charge entirely would make the test false already at a prefix of length one.
- Enforcing positive moments for two individual Schmidt directions gave numerical matrices above the cubic threshold that need not come from gates. Requiring selected scalar marginals to belong to the convex hull of the classical label assignments did not separate the point on a grid of input angles. The rescaling argument for two original rank-one branches uses the endpoint Gram matrix in the game. It does not impose a rank bound on a general four-setting array.
- A relaxation retaining only the six observed qubits of the two mixed branches and their linear marginal identities had positive numerical excess at the cubic threshold. Those identities do not give a construction of the local response isometries.

## A loss from omitting the label condition

Use the [four-setting formulation](paper/schmidt.pdf) with the conventions of Section 3. One possible relaxation keeps the averages on the selected row and column and sums them over *all* label pairs, dropping the condition $q_{ab}=1$. With the difference penalty removed, this replaces the endpoint terms by

$$
 2\gamma(\|K Y\|^2+\|Y L^\top\|^2),\qquad
 K=\tfrac14\sum_i U_i,\quad L=\tfrac14\sum_j V_j.
$$

This cannot give the conjectured upper bound, even when the two averages are equal in every sector. Here is a real two-dimensional example. Let $Y=I_2/\sqrt2$, choose the two coordinate projections with Alice labels $(1,-),(1,+)$ and Bob labels $(3,-),(3,+)$, and set all other projections to zero. Put

$$
 z=e^{i\theta}=(3+i\sqrt7)/4,\quad
 D=3-6z^2-z^4=(103-75i\sqrt7)/32,\quad e^{i\phi}=D/|D|.
$$

Write $\operatorname{Rot}(u)$ for multiplication by $e^{iu}$ on the real plane. Let $U_i=\operatorname{Rot}(-u_i)$ and $V_j=\operatorname{Rot}(-v_j)$ in setting order $0,1,2,3$, where

$$
 u=(0,0,0,\theta),\qquad v=(\phi/2,\phi/2-\theta,\phi/2,\phi/2).
$$

The payoff from the reflections is $R=\operatorname{Re}(e^{-i\phi}D)/4=\sqrt{781}/16$. Indeed, multiplying the rows and columns of the character table by $(-1,1,1,1)$ gives $2I-\mathbf1\mathbf1^\top$. The remaining signs in the two reflections are $(1,-1,1,1)$ and $(1,1,1,-1)$, up to simultaneous reversal. Their normalized inner products use the angles $2(u_i-v_j)$. The two selected means before dividing by $\sqrt2$ are both multiplication by $w=e^{i\phi/2}(3\bar z+\bar z^2)/4$. The penalty is zero. The unrestricted sum of squared entries of either normalized mean is $|w|^2=29/32$. Only the off-diagonal entries satisfy the label condition. Their squared sum is $(\operatorname{Im}w)^2=29/64+3137/(256\sqrt{781})$.

At the cubic parameter $s$, the relaxed expression is above $5.201$ and the original expression is below $5.146$. The comparison is checked by [endpoints.py](checks/endpoints.py) with integer and rational operations.

## Tests beyond the coefficient bound

- Replacing the individual eigenvector equations by equations evaluated at a trial value gave only a small change in the numerical search. Those multipliers would require control of the slope in the unknown optimal value. The deposited certificate uses exact eigenvalue cancellation and the separate estimate on the slope of the variations.
- A relaxation using a common extra entangled qubit in both players' infinitesimal rotations led to tests at unequal ratios of the two amplitudes. For the sampled ratios on one candidate, the most negative direction for the two-slot mask occurred at a one-player test. This gives no general comparison of the two families.
- Introducing local traces of products of the two single tests at the same position supplied extra identities for short words. Physical evaluations on the cubic strategy and on unequal local dimensions agreed. The resulting numerical upper estimates stayed above the cubic score.

## The limit of separate triples

The [one-player overlap region](https://gist.github.com/Magicalliuning/07934432379ae86d8ad68889e83bc37a/d2d8e202d38cfe2b7b247395af8b6a5ff2d32aa6) of Liuning Peng gives the same qubit scalar optimum. Requiring full triple realizability excludes additional Gram matrices. To see this, take three unit vectors with overlaps $1/2,\sqrt{3}/4,-\sqrt{3}/4$ between the mixed pair and from each to the endpoint, and a fourth orthogonal unit vector. The determinant is $3/16$ and the scalar test permits the two Bell probabilities $3/4$. The [disk criterion](paper/faces.pdf#page=6) rules out those signs, whereas equal positive signs are attainable.

[Theorem 4.2](paper/faces.pdf#page=7) extends the criterion to finite lists of accepted vectors with the same responses on three questions. [Corollary 4.3](paper/faces.pdf#page=8) needs only two endpoint combinations at a time. Restricting to a single endpoint combination fails. Indeed let $z_1,z_2$ be orthonormal and $G_{xz}=q(1,0)$, $G_{yz}=q(0,1)$, $\langle x,y\rangle=q^2$ for unit $x,y$ and $q=1/D$. Each individual combination passes but the common test would require $\langle x,y\rangle=0$. The [exact check](checks/faces.py) pairs a positive matrix against the specified entries to get $-q^2/2$.

The list test cannot by itself put the fourth vector into the required range using those responses. A compression argument would also have to preserve the data needed by the fourth decoder.

Imposing positive semidefiniteness on the four accepted vectors and requiring each principal triple to have a separately realizable Gram matrix gives **exactly** $(4+r)/16$ with $r>2$ and $r^3-r^2-20r-12=0$. [Theorem 5.1](paper/faces.pdf#page=10) gives the matrix and realizes its four triples. This is greater than $0.57795$. No argument using only membership in this relaxation can reach the current bound. There is still room to use the operator identities in its proof because in the game the vectors and response maps are shared.

A related loss occurs if both mixed vectors are compared with just one endpoint and the resulting endpoint contribution is doubled. To see it, take unit accepted vectors $x,y,z$ at $01,10,11$, put $s=\tau-4$ and $\gamma=4/(s-1)$. If the two mixed-to-endpoint overlaps were both $\cos\alpha/2$ and the remaining overlap were $\cos(\pi/3-2\alpha)/2$, the sum of the mixed contribution and twice the single endpoint bonus at the cubic trial value would be
$$
 4\operatorname{Re}\langle x,y\rangle+
 4\gamma\,|\langle x+y,z\rangle|^2
 =2\cos(\pi/3-2\alpha)+4\gamma\cos^2\alpha.
$$
Here the endpoint bonus uses the upper eigenvalue of the inverse two-endpoint slack matrix. Maximizing over $0\le 2\alpha\le\pi/3$ gives $2\gamma+\sqrt{(1+2\gamma)^2+3}>5.289>s$. [Proposition 4.5](paper/faces.pdf#page=9) realizes all three overlaps simultaneously. The other endpoint can have a different projection of $x+y$. Replacing both projections by the larger one loses too much.

## From permutations to the unrestricted problem

The [signed matrix reduction](paper/permutations.pdf) leaves two distinct obstacles.

* An ordinary permutation before the fixed decoder need not preserve the address blocks used in the cubic upper bound. Conjugating the transposition $(0\ 5)$ by the decoder at size one suffices. The mixed readout projectors have a commutator with entry $1/4$. Changing the two readout bases cannot make the projectors commute. This rules out a direct use of the block theorem on those gates. It says nothing about other realizations of their scores.
* The reduction permits rational witnesses to a strict improvement. A fixed finite rational alphabet for input amplitudes before normalization is too restrictive to give the supremum. Clear denominators and apply Theorem 6.1. For ternary inputs the parity argument also forces more than one percent zeros at any score at least $\tau/16$. The rounding bound controls the loss from the alphabet restriction as $K$ grows. We lack a corresponding dimension bound or an estimate of $\omega[K]$ sharp enough to take a limit.

One earlier test lifted the endpoint identity by a permutation that fixed every encoded vector. The [current check](checks/permutations.py) uses and asserts literal identities, in agreement with the matrix definition. An independent calculation checked all 4,096 coordinates with both conventions. Changing the orientation of the mixed permutation failed 208 equations in that calculation.

## A linear error in the single-failure mass

The transfer inequality with a spectral cut can have the wrong sign if one discards the difference of the two projected arrays. See [Peng’s obstruction](https://gist.github.com/Magicalliuning/1541b3841057bb9bd88ae736af32ccda/04c08e2ceb6bac1de035c5303f0eaa2454532e4e). We also tried keeping only the two cross-block squares. The numerical examples with nearly scalar mean effects did not give a sharp estimate. A projection onto coordinates of comparable size loses exactly the terms one needs to control if applied without a cost.

[Lemma 3.1](paper/failures.pdf#page=6) uses the weights $4xy/(x+y)^2$ for magnitudes $x,y$. The discarded contribution is bounded by a fraction of the squared difference plus a term from the off-diagonal block. This pays for very unequal Schmidt coefficients. The first calculation in the four-setting array gave a coefficient $161/16$ in front of $m$. The direct single-gate proof gives $7/4$ and works in every local Bell dimension.

Any strict improvement over the cubic strategy would still be compatible with this linear estimate. In fact, if there were a better strategy, one could use orthogonal private labels on both players to take its direct sum with the cubic strategy. With squared weight $t$ on the better tuple and each tuple normalized to unit total mass, both the excess and $m$ would be multiplied by $t$. Thus a uniform upper error of smaller order than $m$ would prove the full bound.

## Private labels and small Schmidt coefficients

* Replacing the local effect at cutoff $1-\theta$ by its polar isometry on the whole retained space costs $O(\sqrt\theta)$ in operator norm. Removing the remaining columns costs $O(\sqrt{\eta/\theta})$ in vector norm. Balancing at $\theta=\sqrt\eta$ and rounding six components only gives $O(\eta^{1/24})$. [The sharper estimate](paper/records.pdf) uses both transfer orders to label the scales coherently on the private spaces. The resulting error is $O(\eta^{1/12})$.
* The first formulation suggested that arbitrary smooth functions of the log Schmidt scale could be applied on one private register with $O(\sqrt\eta)$ error. A review supplied the counterexample $p(t)=\sin(\pi4^{-t})$. The two-by-two example in Section 5 shows why a uniform Lipschitz condition is needed on the negative tail. For even $m$, take squared singular values $2/(2m+1)$ and $2/(2m+3)$ with $\lfloor m/2\rfloor$ flags. The squared error is at least $m/(m+1)$ even as the score defect vanishes.
* In an initial test the transpose of a realified matrix was confused with the realification of its complex transpose. The two operations differ for complex inputs. The corrected test checks this distinction and both transfer orders on the full matrix with four private labels.
* Direct sums can still put arbitrary data on small parts of both private spaces. Recovering the records with a vanishing vector error is insufficient to sign a possible excess linear in the mass of such a summand.

## Endpoint losses and the order of the projections

The [reflection argument](paper/retest.pdf#page=7) keeps two squares and a signed quantity $\mathcal S$. Its sufficient test in Section 6 allows a deduction for the two endpoints having different free vectors. At zero second-step loss the proof gives $\mathcal S\ge3m/4$, with $m$ now the disagreement between the endpoint transfers. A positive second-step loss leaves two terms in (13) controlled only by its square root. In an early expansion we reversed the cross term of the projected difference. The corrected identity is $d\langle X(p-l),r-t\rangle=2(\nu-\eta)$. The [direct check](checks/retest.py) evaluates this independently. The first version of the example interchanged the two digits along with the players at 10 and failed the test for membership in the accepting space. The current example interchanges the players only.

[Proposition 6.1](paper/retest.pdf#page=10) rules out bounding either of the two cross terms separately by a constant times $m+n$. It uses one private qubit on each side before averaging. For a rotation by $\theta$ the [rational check](checks/endpoint_slope.py) obtains the slope $1/32$ in both terms while the two masses are quadratic with coefficients $3/16$ and $5/32$. The remaining positive squares matter.

Decomposing Gram matrices of short products of projections gave a numerical excess over this sufficient test. These matrices need not come from physical responses. Also, the two-way stability comparison applies to sequences tending to the benchmark. It does not imply that every optimizing sequence has vanishing losses.

## Mixing before a fidelity bound

Here is a counterexample to a relaxation of the [single-gate test](paper/schmidt.pdf#page=4). Take the real symmetric involution $W$ of that test, $Y=I_2\otimes X$ with $X=X^\top$ of Frobenius norm one, and a density matrix $H$ commuting with $W$. Write $\Gamma$ for transposition of the first qubit only. For signs $\sigma$ define

$$
 A_\sigma=Y(I+\sigma W)Y/4,\qquad
 B_\sigma=(I_2\otimes\operatorname{Tr}_1 H+\sigma\Gamma(HW))/4 .
$$

Consider the sum of root fidelities $F=\sum_\sigma \|\sqrt{A_\sigma}\sqrt{B_\sigma}\|_1$, where the subscript is the trace norm. Replacing $A$ by its average over several $X$ before computing $F$ can increase the trial expression $2\sum_\sigma\sigma\operatorname{Tr}(A_\sigma\Gamma W)+16 F^2/(s-1)$ past $s$, even if both original terms lie below $s$ for that $H$. Here $s=\tau-4$.

Take residual coordinates $0,1,L,Z$. On first-qubit block $i$, $W$ interchanges $1-i$ and $L$, fixing $i,Z$. Put $k=77/200$, $x=1/(2+k^2)$, $z=x k^2$, $v=kx-1/1000$. Use $X=\sqrt{x}\operatorname{diag}(1,1,\pm k,0)$ with sign mean $v/(kx)$. For $a=3/1000$, let block $i$ of $H$ be diagonal with weight $(1-a)/2$ on $i$, $a/4$ on each exchanged direction, and zero on $Z$.

The scalar trace term is $2x+4v$. On the exchanged pair the two matrices are

$$
 \frac14\begin{pmatrix}x&\sigma v\\ \sigma v&z\end{pmatrix},
 \qquad
 \frac14\begin{pmatrix}1/2-a/4&\sigma a/4\\ \sigma a/4&a/2\end{pmatrix}.
$$

The square of the root fidelity on a two-dimensional block is the trace of the product plus twice the square root of its determinant. On the fixed direction $i$ only the positive sign contributes. [Rational square-root bounds](checks/fidelity.py) certify an excess greater than $0.0000487$ after averaging. This is an obstruction to this particular relaxation. It gives no improved strategy.

## Perturbing the measurements on one side

In [Peng’s formulation](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1#file-note07-md), equation (7) of the [neighborhood paper](paper/neighborhood.pdf#page=3) is the exact remaining comparison. The stronger cost (4) discards two nonnegative differences between contractions. Even here a direct Taylor proof has to control each ordered pair of weighted generator blocks separately. After weighting by a rectangular matrix they need not be opposite adjoints. The correction (17) pays for the two orders together by using orthogonality of the actual rows. Applying the inverse of an auxiliary amplitude instead would be singular on many attaining examples.

The proof controls the exponential remainder, the inactive cross terms and the cost of the corrections by $32\varepsilon$ times the total quadratic error. The finite test has margin $1/1000$. Without control of the generators these inequalities give no positive lower bound. The one-sided threshold test in Proposition 5.1 allows arbitrary fixed measurements. Bounding the order of the program uniformly in Alice’s dimension, or proving the comparison for all such programs at the cubic threshold, remains open.

## Limiting mass on the four questions

The [254-orbit proof](paper/variational.pdf) uses 16,368 equality multipliers. With only normalization, the same coefficients give $0.5748997890666372043335908331$. One can improve the weights without changing any square. Pair both mixed branches with each endpoint in turn. In each triple take weights $7/8,7/8,12/11$ in [Lemma 2.2](paper/faces.pdf). After summing, the eigenvector equations put the averaged mixed mass at most $9/32$ per question on a maximizing sequence. This gives the [stronger bound](certificate/README.md). Charging the absolute residual separately leaves slack. Enlarging the search again gave promising floating-point objectives but no smaller certified bound in that test. An approximate primal objective alone gives no upper bound.

## Variable positions on both sides

The [one-sided calculation](paper/matching.pdf#page=9) retains a Gram matrix of joint vectors after shifting Alice’s setting by Bob’s observed position. Separating the problem by both observed positions can destroy the identity that the Gram matrix within a row is independent of the row. The shifted construction avoids this problem with one fixed position. Using just the planar rotation examples would have given only the lower half of the three threshold results.

In a trial with both positions free, we used character sums of signed projections at each setting, their same-row Gram identities, the simultaneous transpose symmetry and the positive and negative parts of a joint shifted Gram matrix. The resulting relaxed objective still appeared to exceed one at the cubic parameter, even when retaining the difference term. This numerical search gives neither a bound sharp at one nor an array beating the cubic strategy. In particular a pair of positive matrices for the joint signs has to come from the same local maps that give the individual Gram matrices.

At the cubic threshold a necessary condition on each player is that more than $1/455$ of the average mass lies outside any given position. A second requirement in [Theorem 6.1](paper/matching.pdf#page=16) concerns variation of the pulled-back projections on the state. Trying to prove such variation of the numerical frequencies fails. The direct sum over the sixteen translations in Section 6 has uniform frequencies and still attains one. The compression estimate in Section 7 permits all positions, but its two hypotheses are extra restrictions. Assuming them automatically would contradict the sharp relaxed threshold $0.5749677418\ldots$.

## Two pitfalls in accounting for small residuals

Counting all switched slots gives a false estimate for the two mixed questions. Alice and Bob can each offer the same physical qubit in either slot. The two Bell insertions then have overlap $1/2$. Retaining switches in a common direction permits commuting decoders on the two different players. [Lemma 2.1](paper/charges.pdf#page=2) applies this to signed Pauli words as well.

A second trial omitted six one-letter terms per mixed question in the input variation at mask zero. Symmetry identifies their multipliers, but does not set them to zero. The proof retains their coefficient sum, concatenates both questions, and projects perpendicular to that one vector. [The exact check](checks/reprice.py) uses all twenty input rows in the calculation. Removing a term or changing a coefficient is detected in the [tests](checks/test_interval.py).

These corrections improve the numerical comparison by about $5.96\cdot 10^{-9}$ with the same integer factors. They still bound many signed moments separately, without controlling their simultaneous signs at the cubic score. A larger search or a positive numerical margin in a relaxation cannot establish equality without both a valid upper argument and a matching construction.

## Unequal weights and the two-readout hypothesis

In the weighted norm test the four free vectors maximize a quotient with denominator $\sum_f\|v_f\|^2/\pi_f$. The block row with entries $\sqrt{\pi_f}I_f$ must act on $v_f/\sqrt{\pi_f}$ in each coordinate. Using the raw tuple changes the relative endpoint amplitudes. For $t=1/5$ this gives $0.5719121013\ldots$ in the permutation example, strictly below the correct $525/916$. The [direct score test](checks/cyclic_game.py) verifies the corrected score using fractions and rejects the raw tuple.

The [three-row proof](paper/cyclic.pdf) uses equality of the column ranges for each inserted bit. In particular $R=\langle X,Y+LYJ^*\rangle$ relies on this equality. For unrelated gates, contributions with unequal bits can survive, and the relative changes of basis need not be block diagonal. Correcting both readouts gives a bound proportional to the two wrong-label masses. No result here implies those masses vanish along an arbitrary maximizing sequence.

## Extracting a positive contribution from the ordinary squares

A uniform subtraction from all six matrices gives little information when the low eigenspaces have unequal weights. The [diagonal method](paper/charges.pdf#page=5) allows both signs. The negative entries are paid for by rows with larger positive entries, using the exact autocorrelation of the axis weights. The [check](checks/diagonal.py) verifies that the sum depends only on the two masses. Every matrix left over must be positive. The [integer elimination](checks/diagonal.cpp) tests this in both orders on request. The improvement over the [earlier residual calculation](https://github.com/nazeeh111/open-physics/blob/b62918851064409f2c54fc28200cfac92c61fa8d/problems/two-copy-cloning/paper/charges.pdf) is about $3.88\times 10^{-7}$.

An exploratory enlargement to 329 families did not pay for the new residuals by this test, either with a common shift or in a trial combination with the 254-family calculation. This was a numerical search. The proof in the residual paper uses only the latter calculation. A later calculation with more equality multipliers appears below. Estimating single cells of a four-by-four array through pairs of projections and their row and column averages also left slack at the target. The resulting relaxed values supply no strategy.

## Working in the two quaternion frames

The [four-matrix representation](paper/trines.pdf#page=5) keeps the same four endpoint columns on both mixed questions. The product bound (16) pairs an output overlap with an input overlap. Replacing the output support of one matrix by the input support of the other matrix requires a separate justification. At agreement both matrices are Hermitian and commute with their respective frames. This gives the sharp second moment and leads to triples of quaternion directions. Distinct triples can share a line. Treating each line as belonging to a unique triple would lose multiplicities. The projection argument on pages 11–12 works even with repetitions.

The interpolation polynomial on page 9 need not be sharp away from agreement. The [integer obstruction](checks/hermite.py) still applies after the change of basis. Computing the same example in the new coordinates gives approximately $5.20123555$ for the polynomial comparison, versus $5.1308583$ for the true inverse expression, with target $5.19704250$. The polynomial cannot replace the inverse in the unrestricted question. Simple independent norm estimates on the two mixed questions also discard the shared columns. The one-sided estimate on pages 14–15 retains one of the two support constraints, leaving open the case where both projections lose mass.

For unequal weights the two first steps can pass both tests without agreeing. Equations (29) and the following calculation give a strict separation for $2<s<(1+\sqrt{41})/2$. That interval excludes the uniform weight. The [physical checks](checks/trine_frames.py) test complex conjugation, the order of the two spectator factors under padding, the two rechecks, and both the score and the quotient in this example.

## Scalar polynomials for the mixed inverse

[Section 8](paper/trines.pdf#page=17) rules out all scalar majorants of degree at most three at the benchmark, including a different polynomial for each problem instance. The three-cycle by itself has mixed spectral mass on just two nodes. Mixing in a partial swap with relative squared weights $13:3$ requires four moments. A positive quadrature on three points then forces the polynomial estimate above $0.5748311$. The [check](checks/cubic_majorant.py) includes an unused flag to make all three nodes eigenvalues. This does not rule out a higher-degree inequality, a matrix estimate, or the direct use of the inverse.

A stronger test would control both mixed transfers after replacing the endpoint cross term by its largest eigenvalue. Also discarding the condition tying the two averages to a common output label fails in the [rotation example](checks/endpoints.py). Numerical searches with that condition kept have supplied no proof of the stronger test. A trial choice of positive inverse multipliers for the program with one player fixed matched the equality strategy but failed near some four-dimensional gates. The equality equations alone do not give a universal choice of those multipliers.

## Two labels and additional records

In [Theorem 2.1](paper/twolabels.pdf#page=5), transposing the private blocks requires exchanging the second and third coordinates. Omitting that exchange produces a different objective on every random test in [the finite check](checks/twoblock_test.py). The two positive individual terms in (21) are insufficient on their own to give a sign for the full expression. Equation (20) requires any record violating the cubic bound to put more than $(3/3775)^2$ of its squared norm outside every transverse pair.

A relaxation using Gram matrices of the address blocks and their images under each projected change of basis left a positive numerical excess even after including projections at both ends of a product. The observed matrix fit was approximate. It supplied neither a verified upper certificate at the target nor a violating strategy. An independent trial with one player's projections fixed illustrates a separate issue. A choice of off-diagonal multipliers that works at the equality example can fail after a change of basis, even in four dimensions. Solving for the other player at that input still gave a value below the cubic threshold.

In the transverse test, omitting the term proportional to the product of the two angular coordinates loses positivity. Replacing 32 by 16 subintervals in case III also fails at the coefficient level. Both failures are detected by the [regression tests](checks/test_transverse.py).

## Keeping the signs of the residuals

The first trial with 329 word families used fewer equations. Refitting with 29,025 multipliers lowered the [first bound](certificate/extended/README.md). Pushing the smallest eigenvalues of the approximate matrices upward still left significant terms of both signs. Penalizing them one at a time loses the possibility of cancellation. We instead added a nonnegative Gram square on shorter words and removed a multiple of the known sum of the empty-word overlaps. The [new comparison](paper/correction.pdf) keeps the 445 large coefficients through this step. The [second check](certificate/extended/finite.py) keeps every coefficient and changes the rotation equations.

That earlier calculation left a gap of more than $0.00007641545$ between the proofs. A higher numerical score for the relaxed moment problem does not give physical decoders. Extending the search for squared norms alone has supplied no argument that the residual can tend to zero at the cubic benchmark. In the operator test at the start of this file, a general proof still has to control the mixed inverse and endpoint couplings for the same local gates.

## A limitation on smooth matrix estimates

In the one-sided dual from [Peng’s Note 19](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1#file-note19-md), one can seek a matrix with a trace budget separately at each input. Searches for quadratic formulas that were exact on the three-cycle input led to failures even with one label on each side. The [regularity theorem](paper/regularity.pdf) gives an exact obstruction. Every rule with a second-order expansion at zero yields a homogeneous quadratic rule by scaling. Sixteen signed inputs in dimension four then force the three-question threshold. The true one-label threshold is strictly lower.

Normalizing the inputs also leaves an obstruction. An aligned pair in dimension seven has pointwise solutions at the cubic score. At a specific normalized input, no selection can have a second-order expansion. A separate construction with many one-label blocks gives a degree bound for polynomials on the sphere. The [earlier polynomial test](paper/prices.pdf) varies measurement operators. Here the measurements are fixed and the entries of the records vary. A nonsmooth estimate remains possible, as does a proof using the full endpoint penalty.

## Private labels and address contractions

In the [private measurement test](paper/private.pdf) it is essential to sum the orthogonality corrections over all outcomes. Projection onto one private outcome can destroy orthogonality on that side. For instance $(1,1)$ and $(1,-1)$ are orthogonal, but their first components have inner product one. The [tests](checks/test_private.py) include this cancellation. Keeping only scalar bounds for each pair of labels left a positive numerical excess in the search. Full matrices on the two address factors gave the strict separation. The restricted construction has score below $0.57380390463$, so it supplies no improvement in the unrestricted lower bound. Removing the private measurement from the comparison still leaves an unresolved case with two labels in one mixed test and four in the other.

## A rotation that defeats two estimates of the mixed overlap

In the notation of the [single-failure argument](paper/failures.pdf) put $Z=I_2\otimes |X|$ and $s=\tau-4$. One sufficient estimate for the qubit problem is $r+16v/(s-1)\le s$. Two upper bounds on $r$ are

```math
 E_0=\operatorname{tr}(ZRZR),\qquad
 A_0=\left\|\Gamma(ZRZ)\right\|_1 .
```

For the first, apply Cauchy–Schwarz to $Z^{1/2}RZ^{1/2}$ and its partial transpose, inserting a sign factor from $X$ on each side of the partial transpose. The partial transpose preserves the Frobenius norm. For the second, move the partial transpose across the trace and use $\|R\|=1$. Multiplication by the sign involution on the second tensor factor preserves both norms.

Take private dimension one, the ordinary swap and $X=I_2/\sqrt2$. Use a gate which fixes $00,11$ and rotates $01,10$ with cosine $35/37$ and sine $12/37$. With $z=840/1369$, the central block of $R$ has diagonal $(z,-z)$ and off-diagonal $t=1-2(12/37)^2$. Hence $\Gamma R$ has eigenvalues $1+t,1-t,z,-z$. The [exact check](checks/rotation.py) gives

```math
 v=\frac{1296}{1369},\qquad E_0=2,\qquad A_0=1+z,\qquad r=1+z^2 .
```

Even $\min(E_0,A_0)+16v/(s-1)-s>0.025$, while $r+16v/(s-1)-s<-0.211$. No convex combination of these two estimates alone can establish the sufficient inequality. This example does not refute the inequality itself.

## Restricting one side of an address test

The proof of [the two one-sided cases](paper/addresses.pdf) uses extra quadratic forms with the other player's support projections. Charging only entries in each private coordinate loses a global cancellation. For example in case A, the part where the label 1 record can be nonzero and its complement must have common coefficients on the right contractions of the first test. The [tests](checks/test_supports.py) check these shared entries and the full sum.

For case B the left ranges of the two records stay orthogonal when projected onto $\operatorname{span}(b,d)$. In the general binary case take the two rank-one projections onto $(a+b)/\sqrt{2}$ and $(a-b)/\sqrt{2}$. Their projected ranges coincide. This is the obstruction to applying the same argument to an arbitrary two-label test against four labels. The four-label case D permits additional records only in the stated directions.

## Restricting the price to the two block structures

Requiring the dual map to be isometric on every measurement block leaves cross terms between blocks uncontrolled. In the [three-dimensional example](paper/pinching.pdf), the basis directions $h_0,h_1$ lie in different blocks for each measurement. A sum of matrices block diagonal for the two measurements must have entry $G_{01}=0$. The feasible price problem at the three-cycle score has minimum $G_{01}=0.007068241083\ldots$. This obstruction persists for records with full range in each block.

Allowing an extra positive matrix $R$ restores feasibility in the example. For one rank-one record in each list the sharp universal cutoff on the multiplier in $\operatorname{Tr}G+(p-1)\operatorname{Tr}R$ is between $1.9352894097$ and $1.9352894098$. In the general problem an unrestricted price may use cross terms. The exact game comparison also retains a nonnegative term discarded by the price bound.

## Keeping two address directions fixed

For a record list $X_i$, the four projections in [Peng’s formulation](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1#file-note07-md) give orthogonal ranges. Projecting all the records onto a common plane need not preserve this property. If the omitted address directions $e_0,e_1$ occur only at their matching labels, the missing terms $X_i^\top [e_k] X_j$ vanish for $i\ne j$ and $k=0,1$. This lets us apply the projected sum of squares in [the two-direction theorem](paper/directions.pdf). In general, already two orthogonal vectors $(e_0+e_2)/\sqrt2$ and $(e_0-e_2)/\sqrt2$ have nonorthogonal images in the remaining plane.

The finite comparison permits a different distribution among the four shifts at each label, with the sum of the second moments held fixed. The [exact test](checks/directions.py) applies on $19/50\le t\le39/100$. Searching the same quadratic model with just one assigned direction left a negative numerical minimum. That calculation supplies neither a counterexample nor an upper bound for the one-direction problem.

## Majorizing the inverse on its spectrum

A fixed degree fails even after optimizing the polynomial for each pair of spectral bases of binary records. At equality the choice of bases inside a repeated eigenspace can move the spectrum while leaving the records fixed. Simply prescribing a choice of bases at degeneracies cannot repair the comparison. Perturbation to simple positive spectra preserves the lower bound. [Theorem 1.1](paper/spectral.pdf) gives matching rates in the degree for this particular scalar test. The exact inverse and arguments retaining additional terms remain available.

## Changing one purification

Write $A,P,Q,B$ for accepted columns on $00,01,10,11$ in the [three-bit example](paper/failures.pdf). Use the coefficients $a=20/21$, $k=5/13$ and put $c=144/145$, $s=17/145$. On Alice's system for $01$ rotate the orthogonal pairs $h(i)=(1-i,i,1-i)$ and $d(1-i)=(1-i,1-i,1-i)$ by sending $h(i)$ to $c h(i)+s d(1-i)$ and $d(1-i)$ to $c d(1-i)-s h(i)$.

The total squared norm is $N=4a^2+2(2+k^2)$. In order $AB,AP,AQ,BP,BQ,PQ$ the six inner products are

$$
 a^2/2,\quad a(1+c)/2,\quad a,\quad ac,\quad a,\quad (c+k(1+c))/2 .
$$

In just the $BP$ term change Bob's $P$ vector $(j,1-j,1-j)$ to $\tfrac35(0,j,1)+\tfrac45(1,j,0)$. The new vectors are orthonormal and orthogonal to each unchanged $(r,j,r)$. This preserves the reduced operator on Alice and the referee while raising the $BP$ term by $7aks/10$. The column quotient, obtained by adding twice the sum of the overlaps to $N$ and dividing by $4N$, increases from $196574291/342528280$ to $197224031/342528280>0.5757$. This exceeds the [earlier unrestricted upper bound](paper/correction.pdf). Thus optimizing purifications independently for each pair is too loose. The [exact check](checks/purifications.py) computes the reduced operators, all six overlaps and both quotients.

## A scalar multiplier in the four-setting test

A stronger version of the obstruction in [Section 3.3](paper/schmidt.pdf) reaches the parameter of [the separate-triples relaxation](paper/faces.pdf).

Use the notation of Section 4 of the Schmidt paper. Drop the skew penalty as an upper test. Put $Q_i=\sum_t Q_{it}$, $W_i=\sum_t tQ_{it}$, $G_i=\widehat B_i$, $K=\frac14\sum_i V_i$, $\gamma=4/(s-1)$ and $c=\sqrt{\gamma/2}$. A tempting certificate uses symmetric $H_i,E_i$ and scalars $h,w$ with $w\ge0$,

$$
\sum_i H_i=sI,\qquad \sum_i E_i\preceq (4-2h)I-wK^\top K,\qquad
\begin{pmatrix}
H_i-\epsilon G_i/2-\gamma K^\top(Q_i+\epsilon W_i)K&-c I\\
-c I&E_i+\epsilon(hG_i+wK^\top W_i K)
\end{pmatrix}\succeq0
$$

for each $i$ and both signs. To see sufficiency, fix $(k,t)$, take $\epsilon_i=t\chi(i,k)$, and take the same second vector $z\in\operatorname{ran}(I+tB_k)$ in each block. The lower-right sum on this range is at most $4I$ since $\sum_i\epsilon_iG_i=2tB_k$ and $\sum_i\epsilon_iW_i=tF_k$. Optimize over $z$. The cost removed is $4c^2\|(I+tB_k)\bar x/2\|^2$ for $\bar x=\sum_i x_i/4$, which recovers the missing bonus $2\gamma\|(I+tB_k)\bar x/2\|^2$.

Consider the bent signs $a=(-1,1,-1,-1)$, so $\widehat a=a$ with the normalized character table. There is one basis vector in each label $(i,a_i)$ and no others. Choose permutations $V_i$ sending the last coordinate to the unique disagreement between $a_i$ and $a_l\chi(i,l)$, and the first three to the other coordinates. The disagreement indices are a permutation of the four slots. Thus $B_i=G_i=a_i J$ with $J=\operatorname{diag}(1,1,1,-1)$. With $x=(u,u,u,v)$, $3u^2+v^2=1$, and $y=(1,1,1,1)/2$ we have $Kx=\langle x,y\rangle y$ and $Ky=y$.

Now test the four positive matrices at signs $\epsilon_i=a_i$, with the same pair $(x,z)$ and $z=c\langle x,y\rangle y$. These four signs cannot arise from one label, but all four inequalities are needed by the proposed certificate. Since $\langle y,Jy\rangle=1/2$ and $\sum_i a_i W_i=I$, both multipliers cancel exactly. Positivity implies

$$
s\ge 2(3u^2-v^2)+\gamma(3u+v)^2 .
$$

The largest eigenvalue in the coordinates $(\sqrt3u,v)$ is $2\gamma+2\sqrt{1+\gamma+\gamma^2}$. For $s>2$ this requires $s^3-s^2-20s-12\ge0$, hence $(4+s)/16\ge0.57795645839\ldots$. Already $(u,v)=(2,1)/\sqrt{13}$ excludes $s\le 26/5$. This is a restriction on the certificate only. It persists with scalars selected after seeing all of Bob's operators. A possible stronger choice replaces $hG_i$ by $(LG_i+G_iL)/2$ and $2hI$ by $2L$ with symmetric $L$. On the required subspace the identities still cancel. The test on the four forbidden signs then no longer cancels all multipliers.

The obstruction uses four signs that do not occur together at a single label. The [exact check](checks/scalar_multiplier.py) verifies the permutations and compares the upper test to the cubic for the relaxation. The [physical rank-one threshold](paper/product.pdf) is strictly lower.

## Dropping the cost of disagreement

Under the compatible-label hypothesis of the [finite-shift paper](paper/shifts.pdf), the difference of the two means in the four-setting test matters even for the supremum. The second [integer example](checks/shifts.py) exceeds the unpenalized comparison at $s=647/125$. The same input fails that comparison with the full cost restored. The [direct test](checks/shifts_game.py) checks the two signs and the physical score separately. Sections 4 and 5 of the paper prove nonattainment at zero cost and a strict loss at full cost even with arbitrary finite dimensions. Equalizing two maps by dilation preserves an input rank but can change the disagreement. It cannot on its own prove that the two penalized thresholds coincide.

## Bounding one mixed question separately

A reduced inequality can fail even when the four original local bits commute. Consider the $01$ question and write the referee bits as $i,j$. At the endpoints the tested outputs use the original coordinates. On $01$ insert Alice's tested bit $i$ and apply $O_i$ to her remaining qubit. Insert Bob's tested bit $j$ and apply $O_j$ to his remaining qubit. On $10$ use swaps. Write $k,l$ for Alice's second and Bob's first bit. For a real mixed input $D$ the amplitudes in these two slots are $Z^{ij}=O_i D O_j^\top$.

Set $G=(s-1)/2$, $x=0.20623922$ and $r=0.57884993$. The trial estimate allocates $G+x[k\ne i]$ of the endpoint diagonal to the overlap with $01$ on Alice's untested side, with the same rule on Bob's side. At fixed $i,k$ completing the square in the endpoint vector gives the first term below. The second is its reflection. The proposed weights for the overlap with $10$ are $w_0=1,w_1=r,w_2=2/s$, indexed by the number of disagreements. The two mixed tests agree on their readouts only for $i=j$. The estimate would need

$$
\sum_{i,k}\frac{(Z^{i0}_{ki}+Z^{i1}_{ki})^2}{G+x[k\ne i]}
+\sum_{j,l}\frac{(Z^{0j}_{jl}+Z^{1j}_{jl})^2}{G+x[l\ne j]}
+\sum_{i,k,l}w_{[k\ne i]+[l\ne i]}(Z^{ii}_{kl})^2
\le s\|D\|_F^2 .
$$

Take $O_0=I$, $u=13/200$ and

$$
O_1=\frac1{1+u^2}\begin{pmatrix}1-u^2&2u\\-2u&1-u^2\end{pmatrix},
\qquad D=\begin{pmatrix}712&-122\\-122&680\end{pmatrix}.
$$

The [rational check](checks/isolated.py) gives an excess greater than $0.00039\|D\|_F^2$. This excludes the indicated allocation. A violation of the reduced inequality gives no higher game score. Trying to improve the allocation by charging a missing match to both endpoints also leaves a gap. If the first endpoint label is $x_1\ne i$, a missing overlap at the address $(x_1,j)$ imposes no such restriction at $(i,j)$.

## A qubit remaining after one mixed insertion

When the original tested computational bits commute on each side and Alice has two qubits, her four address spaces are lines. Each mixed question leaves a qubit on which the two possible insertions define two binary measurements. Replacing both by one classical measurement discards their relative angle. The [operator comparison](paper/qubit.pdf) keeps the angle, uses a common bound for all of Bob’s outcomes and proves positivity at both ends of each interval. With no private space on either side, the parity cases with matching offsets require a further analytic estimate. It separates the two angles by a quartic inequality. The argument uses the one-dimensional address spaces and does not extend directly to arbitrary multiplicities.

## Moving a mixed cost to the opposite setting

The [bit-flip calculation](paper/angles.pdf) works in arbitrary dimension with commuting original computational bits under either of the two extra conditions there. In the designated case one cannot simply condition on the conjugated bit and every original outcome. On the common block it suffices to add the separate minimum of each of two functions. The mixed potential selects the same endpoint outcome before and after the opposing setting changes. An earlier trial allowed dependence on the XOR alone. It still canceled but had too little freedom to close the numerical test.

Allowing all angles in the same two-by-two splitting left a numerical excess in the mixed budget. Adding quadratic terms in the two residual measurements and requiring a common Gram matrix on the observed labels reduced the excess in a finite test without eliminating it. These searches do not refute the score bound for commuting bits. If the original computational bits themselves fail to commute, even the joint sector labels used in the proof are unavailable.

## Separate trace data in a one-sided bound

In the [four-setting formulation](paper/matching.pdf), let $p_A,p_B$ be the two matched bonuses and $\kappa$ the correlation. With $s=\tau-4$, a sufficient test is

$$
 \kappa+\frac{8p_A}{s-1}+\Lambda(A,X)-\Lambda(B,X)\le s/2 .
$$

Averaging with the swapped inequality would cover both bonuses. For $D=X^{1/2}$, the [missing power sum result](paper/moments.pdf) rules out any function of the common Schmidt matrix, dimension and individual traces of words in $D,D^{1/2}A_iD^{1/2}$ up to a fixed degree. The corresponding data agree through any prescribed degree, yet the left side exceeds the target by more than $0.000095$. This is a loss in a sufficient test. The example gives no increase in the game score. Mixed words or a different placement of powers of the Schmidt coefficients may carry more information.

A different test splits the correlation around the averages. In the notation of the paper define $M_i$ by the formula for $A_i$ with $U_i$ replaced by $K$ and define $N_j$ from $B_j$ and $L$ in the same way. Write $\widehat B=HB$ and $\widehat N=HN$, where $H=S/2$. For a real parameter $h$, replacing the cross term between $A-hM$ and $\widehat B-h\widehat N$ by the arithmetic mean of the two squared norms adds

$$
\frac18\sum_i\left\|D\big(A_i-\widehat B_i-h(M_i-\widehat N_i)\big)D\right\|_F^2.
$$

With the disagreement penalty omitted this stronger test gave a numerical excess at $h=1/2$ in input dimension four. The underlying unmodified expression was below the target. In another test we split the orthogonal records into signed positive parts and formed Gram matrices of products of their square roots, including products with the matrix units between the factors. Enforcing the common inner products and both sets of label orthogonality constraints removed the first numerical optimizer but left other relaxed points above the target. Neither search gives a physical violation or a certified improved upper bound.

## A fifteen-parameter family of prices for orthogonal records

Use the two orthogonal families of records in [Liuning Peng's Note 7](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1#file-note07-md) and the signs $c_{ij}$ of the symmetric character table, with $f_j(i)=c_{ij}/2$. Take two arbitrary orthogonal matrices $U,V$ of order $n=4r$ with rows $u_i,v_j$ in $D\otimes\mathbb R^r$, and labels $p_i,q_j$ in the four-element group. Let $a_i=\langle e_{p_i}|u_i$ and $b_j=\langle f_{q_j}|v_j$ be rows, and define $T_{ij}=c_{p_iq_j}\langle u_i,v_j\rangle$. Use $s$ for the root greater than 5 of $s^3-2s^2-17s+2=0$.

Consider the quadratic form
$$
 L(X,Y)=sN-4\langle XT,Y\rangle-\frac4{s-1}(\|A\|^2+\|B\|^2)
            +\frac4{s^2-1}\|A-B\|^2
$$
where $X,Y$ are arbitrary $4$ by $n$ matrices with columns $X_i,Y_j$, $N=\|X\|^2+\|Y\|^2$, $A=Xa+Yb$ and
$$
 B=\sum_i\langle e_{p_i},X_i\rangle u_i+\sum_j\langle f_{q_j},Y_j\rangle v_j.
$$
Reshape this last row as a $4$ by $r$ matrix with address first. Inner products and norms are Euclidean or Hilbert–Schmidt. A physical left private space gives a list of such pairs with the sum of $X^\top X$ block diagonal in $p$, and the sum of $Y^\top Y$ block diagonal in $q$. Indeed take the records $\sum_{p_i=p}X_i u_i^\top$ and likewise on the other side, stacking all private coordinates. These conditions are precisely orthogonality of their left ranges, while the bases give orthogonality of right ranges. Conversely one may choose bases in the right ranges of the records and pad to full bases. Thus the [upper test for orthogonal records](paper/twolabels.pdf#page=4) is equivalent to nonnegativity of the sum of the displayed forms under those constraints in all dimensions.

A sufficient certificate for a fixed pair of bases consists of symmetric matrices $H,K$ zero on the respective diagonal blocks with
$$
 L(X,Y)+\operatorname{tr}(H X^\top X+K Y^\top Y)\ge0
$$
for every single pair $X,Y$ without constraints. This is also necessary by semidefinite duality on the sum of outer products of vectorized pairs, with total norm squared normalized to 1. A normalized identity is strictly feasible.

We tested a family of 15 coefficients in this dual. Write $\Delta_p$ for deletion of the off-block entries in the $p$ partition. Let $U_0=U,V_0=V$ and let $U_1,V_1$ have rows $e_{p_i}\otimes a_i$ and $f_{q_j}\otimes b_j$. Order the four matrices
$$
 T_{hl}[i,j]=c_{p_iq_j}\langle (U_h)_i,(V_l)_j\rangle
$$
by $00,10,01,11$. Put $P=\Delta_p(aa^\top), Q=\Delta_q(bb^\top)$. For $H$ take a linear combination of
$$
 U_1 U^\top,\quad TQT^\top,\quad P TQT^\top,\quad PTT^\top,\quad aa^\top,\quad
 T_{\alpha}T_\beta^\top \qquad(\alpha\le\beta)
$$
with symmetric parts taken and diagonal blocks removed. For $K$ exchange the two bases and labels and use the same coefficients. This is the family tested here. Other choices, including more general dependence on both bases, remain possible.

The [data](checks/price_family.json) contain ten pairs of bases of order four or eight and sixteen directions. Each orthogonal matrix is a product of Householder reflections in increasing starting coordinate followed by a diagonal sign matrix. Treat the bases as a single direct sum of dimension 72 by putting the private spaces in orthogonal summands, retaining their address order. All fifteen functions restrict to the corresponding functions on each summand. This follows by taking inner products, contractions of the addresses and matrix products separately on the orthogonal summands.

For each direction divide by $N$, giving a constant and fifteen coefficients. The [integer and rational check](checks/price_family.py) bounds every constant from above by using $5.19704249<s<5.1970425$ in the appropriate terms, with exact signs of the cubic. All matrix operations use integers with the displayed factors of two included before division. There is a positive mixture cancelling the fifteen columns. To verify this, form $M$ with the constant column replaced by ones. For an approximation $M_0$ with entries truncated to 24 places, take $J=(M_0^\top)^{-1}$ in exact arithmetic. Then $\|I-J M^\top\|_\infty\le r=16\|J\|_\infty 10^{-24}<1$. Thus the solution of $M^\top w=e_1$ is within $r\|Je_1\|_\infty/(1-r)$ of $Je_1$ in maximum norm. All weights exceed $0.000013265$ and their weighted upper bounds sum to less than $-3/10^7$.

A second implementation uses the opposite order of reflection application on columns and directly solves for integer null weights by fraction-free elimination. It uses monotonicity of $L$ in $s$ from $\|A-B\|^2\le2(\|A\|^2+\|B\|^2)$. It gives the same conclusion. The example rules out this family. Negative individual matrix directions need not combine to give block diagonal sums and do not give a cloning strategy.

## Eliminating the endpoints and testing Pauli words

After fixing Alice, one can eliminate $00$ and $11$ together. We first tried a short expansion in products of Bell projections. Fitting the coefficients to finitely many decoders worked on the first sample. Searching over the decoders after each fit produced new negative directions even with products of length three. A direction in that matrix comparison is not a strategy. The [Pauli word calculation](paper/bellwords.pdf) treats the full spaces of length at most three, allowing all coefficients to depend on the instance. It proves that even this larger choice cannot give a bound as low as $0.575$.

For every length $m$ the corresponding threshold $\alpha_m$ is determined by a finite semidefinite program. At length three the program has a witness in dimension $2192$ for Alice and gives $0.57631533<\alpha_3<0.57631548$. Some finite length gives a bound below $0.575$, since the tests decrease to $\omega_{\rm c}$. We do not know the first such length. The extension of Bob's operators uses cyclic spaces for **all** words at the limit. At finite length the test controls only finitely many marginal equations. No construction of separate finite player systems at the limiting score follows from this argument.

The gap for this earlier signed comparison was
$$
0.00007458209985164681 < U-\tau/16 < 0.00007458209985164682,
$$
with $U$ from the [signed comparison](checks/interval-signed.json). The [current interval](checks/interval-short.json) has gap strictly between $0.00007450809169504211$ and $0.00007450809169504212$. Proving the first matrix inequality in this file for all decoders would give $\omega_2=\tau/16$. A strategy exceeding the cubic value would instead require another upper comparison or a sequence reaching a proved bound.

## Testing two commutator conditions on spectral data

In [Peng's Note 28](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1#file-note28-md), put $t=2/s$, $\theta=1-t$, $d=8/(s-1)$ with $s=\tau-4$. After separating the readout difference and the sign disagreements the remaining form divided by $s$ is
$$
 H=\|t(X-Y)+\theta(U-V)\|_F^2+2\theta\langle U,V\rangle_F .
$$
Here is a failed test of the idea that the skew parts could control this expression. Impose $U-U^\top=-(V-V^\top)=-(2/d)[X,Y]$ and take $U=PX,\ V=QY$ with orthogonal projections $P,Q$. Use $a=0.08075151$ and $r=1.2093593$ in radians. Write $W$ for rotation by $r$, $X=\operatorname{diag}(1,a)$ and $Y=W\operatorname{diag}(a,1)W^\top$. For
$$
 h=\tfrac12\arcsin\!\left(\frac{4(1-a)\cos r\sin r}{d(1+a)}\right)
$$
project onto the lines of angles $\pi/2+h$ and $r-h$ respectively. The commutator equalities follow by comparing the upper right entries. Direct numerical substitution gives $H\simeq-0.00681648$. The complementary lines have overlap about $0.54618$, above $1/2$. This calculation tests weakened conditions only. It does not realize the address projections.

In a separate numerical test of the four-setting method we added Gram matrices for ordered products with common indices and their adjoints. Averaging the squared norms of the two sides still gave relaxed excesses of about $0.0528$ with two lists and $0.0239$ in the single-list version. These are solver estimates. We did not obtain a bound or a realizable violation from them.

## Replacing the two address terms by a single term

In the rectangular version of the [record comparison](paper/regularity.pdf), try replacing the sum of the left and right squared contractions by twice the left term, still dropping the nonnegative disagreement cost. This would suffice if it held for all data, by applying it also to the transpose. Already one record per side rules it out.

Take $s=\tau-4$, $d=8/(s-1)$ and address vectors $e,f$ with inner product $1/2$. Use the two unit rank-one records $xv^\top,yv^\top$ with the same right vector $v$. In the plane of $e,f$, turn $e$ toward $f$ and $f$ toward $e$ through the same angle $\alpha$ to get $x,y$. With a one-dimensional left private factor, the ratio of the reward to the total record mass in the modified comparison is
$$
 2\cos(\pi/3-2\alpha)+2d\cos^2\alpha
 =d+(1+d)\cos(2\alpha)+\sqrt3\sin(2\alpha).
$$
Its maximum is $d+\sqrt{(1+d)^2+3}>5.28>s$. For example $5.19<s<5.20$ gives $d>40/21$. Thus this replacement loses the target even before optimizing the label sets. The example makes no assertion about the two original contractions.

## Finite word length and the remaining gap

The [rounding argument](paper/rounding.pdf) supplies an explicit sufficient length to reach any score strictly above the [rounding endpoint](checks/interval-commuting.json). It first completes two missing matrix algebras, then allows a controlled increase of their commutators at each variation. The bound on the sum of the step sizes uses the change in the inverse square root of the excess. A positive commutator tolerance is essential to this calculation. We have no way to turn the rounded model into a pair of spatially separated channels with comparable score. The length estimate measures the excess over $U$, which may be strictly above the commuting value.

## Why more coefficient sizes do not suffice for the pairwise test

The [spectral approximation](paper/levels.pdf) retains the ranks as free variables. It bounds the error by $2/(k+2)$ for a geometric progression of $k$ permitted positive values. In (5) these are restrictions on the two free vectors of a four-branch quotient. Forming a strategy by adding the inserted vectors need not preserve this restriction on the resulting state's accepted vectors.

The relaxation in Section 5 keeps the Gram matrix of all address blocks of the spectral projections, their common identity, the within-family projection equations and the positive matrices for each ordered pair. The [two-level table](checks/levels/two-level-table.json) passes all 1,156 pair tests and the positivity test for the bordered matrix of order 513. At $s=3256/625$ its normalized residual is greater than $4\cdot 10^{-4}$ for magnitudes $1,1/3$. The same table gives a positive residual whenever the ratio is between $315/1000$ and $340/1000$, by the concave quadratic in Section 6.4. Every prescribed grid with $k\ge1157$ contains such a pair. This forces the relaxed value above $0.5756$, even though the unrestricted value is below $0.57488973830424$. It rules out sufficiency of the listed constraints. There is no physical counterexample here.

We also tried eliminating one list of records after linearizing the endpoint term. The numerical test kept the Gram matrix of the address blocks of the other list acting on an eigenbasis, together with the eigenvalue-weighted basis vectors. Even with the disagreement term the solver reported an excess around $0.053$ in the comparison with $s=\tau-4$. Its feasibility residual was around $10^{-6}$. The exact two-level obstruction above concerns a separate relaxation and requires no numerical feasibility assumption.

## Changes to the accepted inputs

In the [new calculation](paper/increments.pdf#page=4), keeping only the change in the coefficient of the input norm corresponds to setting $T=0$. The input search gave a positive contribution in that case, but the remaining terms could also be used. The optimized change on a fixed span has a positive semidefinite constraint. We used the relaxation to select integer columns and [verified the result](certificate/increments/README.md) with the columns fixed. No optimality of the selected columns is needed. Changing the gates as well led to thousands of additional moments in a trial expansion. We found no corresponding proof at the cubic score.

For the [equivalent two-matrix question](paper/twolabels.pdf#page=5), another trial diagonalized the orthogonal matrix and formed the Gram matrix of blocks of each symmetric matrix between its spectral projections, keeping the address indices. The numerical relaxation left negative directions even on some small grids of phases. Such a matrix of pairings need not come from two symmetric matrices with zero product. No counterexample or unrestricted strategy follows.

## Subtracting the full readout disagreement

In [the weight comparison](paper/supportweights.pdf), setting $\sigma=d$ subtracts $d\|A-B\|^2$ from the cost. At $s=9/2$ the resulting bound is nonnegative under invariant supports, even without the private transpose term. Here is an exact obstruction to removing the invariance hypothesis from this stronger estimate.

Use private dimension one, the standard $e$ basis, $f_0=(1,1,1,1)/2$ and $f_1=(1,1,-1,-1)/2$. Write $[v]$ for the projection onto a nonzero vector, dividing by its squared norm. Let $P$ project onto the space where the last two coordinates are equal. Take
$$
\begin{aligned}
 U&=[(-5,1,0,0)],& V&=[(1,5,-1,-1)],\\
 W&=[(7,14,-8,-8)],& Z&=[(128,-72,-7,-7)],\\
 X_0&=3U,& X_1&=3(P-U)+11V,\\
 Y_0&=5(P-W)-3Z,&Y_1&=14W.
\end{aligned}
$$
All other records vanish. Both same-list products vanish, but $X_1 E_0 X_0\ne0$. With $d=(s-2)(s+1)/(2s)$ the [exact test](checks/omit_difference.py) gives $N=439$ and
$$
\begin{aligned}
 sN-4r-2d(\|A\|^2+\|B\|^2)&=-2082449357/4412454228,\\
 sN-4r-d\|A+B\|^2&=5745404689/1357678224.
\end{aligned}
$$
The second expression retains the disagreement cost. This weighted example gives no violation of the original comparison.

A separate search kept the Gram matrix of products of the four-label records and short words in the projections and address matrices. We included the private transpose. At the uniform parameter, expanding one set of 112 words to 160 left a negative numerical residual near $-0.050895$ after normalization by $N/2$. The moment data need not come from matrices obeying the product constraints. This search gave neither a strategy nor a certified improvement.

## Replacing a spectral basis by a tight frame

The [record comparison](paper/supportweights.pdf) requires orthogonality within each list. An attempted upper bound keeps the first list fixed and diagonalizes the second. Each eigenvector would be bounded separately by its quadratic form in a common price matrix. This fails even with equal readouts.

Take $s=5197043/10^6$, $t=2/s$, $d=8/(s-1)$. This $s$ is strictly above $\tau-4$ by substitution in the cubic. Use the orthonormal directions $a,b,c,e$ and the paper's labels $e_\pm=(a\pm b)/\sqrt{2}$ and $f_\pm=(a\pm c)/\sqrt{2}$. All four signs between these labels are positive. In private dimension one take $X_+=[e_+]+t[c]$ and $X_-=[e_-]$. Write $X=X_++X_-$ and $A=\sqrt2\,a^\top$.

A spectral direction $v$ of the second list has eigenvalue $y$ and label $f_z$, $z=\pm1$. Its term in the comparison, after expanding the two readouts, is
$
 L(v,y,z)=s y^2\|v\|^2-4y\,v^\top Xv
 -d\big(y^2(f_z^\top v)^2+2(Av)y f_z^\top v\big).
$
For an orthonormal basis the total cost is $s(2+t^2)-2d+\sum L$. Thus a symmetric $G$ with $L(v,y,z)+v^\top Gv\ge0$ on all directions and $\operatorname{Tr}G\le s(2+t^2)-2d$ would suffice for these labels.

Such a price would work on any weighted family with $\sum u vv^\top=I$. Put $q=197/200$, $p=7$, $w=(1-q^2)/(p^2-q^2)$. For each sign take $v=a+zhc$, $y=2/(1+h)$, with weights $(1-w)/2$ for $h=q$ and $w/2$ for $h=p$. Include $b,e$ with weight one, positive label and eigenvalues $t,0$. These directions satisfy the identity resolution and $y f_z^\top v=Av$ separately. Yet the [rational calculation](checks/frame_price.py) gives
$
 s(2+t^2)-2d+\sum u L(v,y,z)<-1/3000.
$
The same obstruction holds at $\tau-4$ by keeping all records and coefficients $y$ fixed and decreasing $s$ in the cost. Transferring a multiple of the squared readout difference does not affect this example. The directions overlap and give no admissible spectral basis.

## Where the commuting bit proof stops

For the original computational readouts the [ordered projection comparison](paper/readouts.pdf#page=5) uses vectors $S_\ell P_k u$. Summing over $\ell$ removes the off-diagonal terms of the fixed matrix. Replacing these vectors by joint outcomes of $S$ and $P$ would require an extra commutation. For example, set $P$ to the first coordinate projection and $S$ to the projection onto $(1,1)/\sqrt2$. Then $PS-SP$ has operator norm $1/2$, although the sum over $S,I-S$ used by the proof is exact. This pair occurs with a controlled real rotation by $\pi/4$ as in the paper.

Let $u$ denote the eigenvalue of the symmetrized product of the two reflections. There are two distinct limits here.

- At $u=1$ the exact proof uses different coefficients from those on $[-1,1/8]$. Simply extending the interval formula beyond $1/8$ need not preserve positivity. [The test](checks/readouts_limit.py) evaluates the same matrices at $u=1/4$. For $U=1$, multiplying the fourth-order determinant in (17) by $10^{16}$ gives a number strictly between $-318380109587$ and $-318380109586$ in set B, and between $-315354596256$ and $-315354596255$ in set C. This tests the fixed coefficients. It supplies no strategy beating the cubic value.
- With arbitrary original bits even the common sectors indexed by $\alpha,\beta$ can fail to exist. Nothing in the unitary extension of a channel gives that commutation. The ordered comparison handles the extra conjugated measurement after the original sectors have been formed.

## Why positive parity error still matters

For a given strategy write $p$ for its score and $n=4p$. Let $d_0$ be the sum over both mixed questions of the probabilities of passing and then getting the parity wrong with the opposite responses. The [parity estimate](paper/parity.pdf#page=2) gives
$$
4n(p-\tau/16)\le21\,000\,000\,d_0.
$$
The sign split acts on one player's free input. For the endpoint contraction on the other player, the proof keeps the inserted bit as a separate index until after taking the squared norm. This uses actual orthogonality of the insertion ranges.

Even identity responses can have positive error. In the successful 01 component take the two unused qubits in $|00\rangle$. The 10 responses predict equal bits with certainty while the two referee parities are equiprobable. This gives conditional error $1/2$. Under the commuting-bit assumption the [smaller ceiling](paper/parity.pdf#page=8) confines any improving top state to a narrow interval of errors. It does not rule out that interval.

## Retaining part of a projected square

The [four-corner calculation](paper/retained.pdf#page=10) first collects signed terms belonging to the same moment. Estimating the constant term and slope separately loses this cancellation. At a trial value different from the true supremum the one-sided equations need not vanish. The proof uses them as equalities only at the supremum. Convexity then allows two evaluations for each of the two extreme endpoint masses.

The [second expansion](certificate/retained/replay.py) keeps both projections in the eight auxiliary squares. The main verifier contracts each pair of projections first. They agree on the complete signed lists. Varying one endpoint by a continuum of possible tangent weights can tune this comparison but cannot by itself justify convergence to the cubic score. The interval between the proofs remains positive.

## Combining old and new signs

A first search retuned only the multipliers of the 164 original equations and two further identities. The gain was small. We then used the fact that the differentiated rotations preserve the number of player letters after reduction. This permits exact recovery of the 4,978 nonmass terms of length at most four, without recomputing pivots on longer words. An optimization with explicit absolute values reached its time limit. Optimizing the equivalent linear objective with bounded moment variables instead provided signed multipliers. We combined several choices, rounded their integer coefficients and [verified each of the four comparisons](checks/interval-short.json). Neither the trial vectors used in this search nor a finite list of moment tests supplies a physical strategy above the cubic score.

## Keeping the two single-pass errors separate

The [one-sided estimate](paper/oneway.pdf) factors each column as four right unitary translates of a fixed matrix. Projecting by the spectrum of their average isolates an almost constant part. On the remaining directions, the small first error controls the image under the recheck. A second projection on the left controls the angle. Using one fixed support on the right after translating would lose an orthogonality. The proof instead keeps the support for each cell.

The approximation costs include $\sqrt{\Delta}/t$ and $t^2$ after normalizing the mixed mass to one. Taking $t=\Delta^{1/6}/2$ gives a cube-root error. At zero error we can send $t$ to zero while keeping a penalty for the opposite error. With both errors positive, adding the two reflected inequalities allows a gain. We would need an estimate that retains more of the negative terms or a strategy exploiting this case.

## Changing the fourth label at one question

The [two-list proof](paper/routing.pdf#page=6) computes the overlap before the private rotations and the endpoint terms after them. The same rotation on two entries allows their inner product to move between lists. To handle a change of position we kept a squared norm of the original fourth-label entries and two squared norms of the linear term in the change. Charging both position sets at the same rate gives the first bound. The second spends less on the old positions, where the polar decomposition makes the change quadratic in a small mixing amplitude.

Allowing an arbitrary unitary on the two fourth-label words led to a different search. We used lists before and after the unitary, added lists that change one set of coordinates at a time, and then tested a joint list with extra partial-trace identities. Even the joint numerical search left a negative eigenvalue of order $10^{-5}$ after accounting for the requested positive margin. The [new proof](paper/completion.pdf#page=8) explains what was missing. Flipping the second referee bit gives another optimal pattern in which the fourth label is used and both players always switch. We included those directions, separated the independent phases and checked a matrix with 14 independent null vectors. The remaining 662 directions admit a strict positive margin.

The fourth-label certificate by itself does not cover a response that also mixes the two words at the third label. A trial calculation allowed independent completions on the pairs $(1,6)$ and $(2,5)$, using the binary word labels of Figure 1. Even with the endpoint difference retained, a numerical fit of the enlarged form left a negative eigenvalue near $-0.06$. A failed search is inconclusive about the existence of a certificate.

## A failure of estimates using only the means

One way to use the [three-measurement formulation](paper/fixed.pdf) is to fix the unitaries on the right of the [two arrays](paper/oneway.pdf#page=3). Consider a scalar row of the resulting matrix problem. Write $u_{ij}=\overline W_{ij}x_j$, $v_{ij}=\overline V_{ij}y_i$, where $W,V$ have entries of modulus one. With $p=u_{00}+v_{00}$, $w=\sum_{ij}(u_{ij}+v_{ij})/4$ and $g=4/(s-1)$, the expression to dominate at that row is

$$
2\operatorname{Re}\sum_{ij}\overline{u_{ij}}v_{ij}+g(|w|^2+|p|^2)-\frac4{s^2-1}|p-w|^2.
$$

Try to pay for this by $x^*H x+y^*K y$ with Hermitian $H,K$ of diagonal $s$. The off-diagonal terms cancel on summing over the full orthogonal records. Allow arbitrary dependence on the four column means of $W$ and the four row means of $V$.

This cannot work. Use a balanced sign vector $a$ and set $W_{ij}=(1+\mathrm i a_i a_j)/\sqrt2$. First use $V=W$ and $x=y=(1,1,1,1)$. Then use $V=\overline W$, $x=\mathrm i a$, $y=a$ for each of $(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)$. Every mean is $1/\sqrt2$. In all four tests $u=v$. Dividing by $\|x\|^2+\|y\|^2=8$, the first term is 4. The two quantities $(|w|^2+|p|^2,|p-w|^2)$ after the same division are $(9/2,5/2)$ in the first test and $(1/2,1/2)$ in each other test. Each list of input vectors has sum of outer products $4I$. Averaging thus forces

$$
 s\ge4+\frac{6}{s-1}-\frac4{s^2-1},\qquad
 s^3-4s^2-7s+2\ge0 .
$$

For $s>5$ this requires $s>5.2587$, whereas the cubic strategy has $s=\tau-4<5.198$. The four tests use different unitaries. They exclude a common choice of multipliers based on the means and give no higher game score. A trial formula adding the overlap of the two unitary lists passed the equality equations at the cubic example but failed on varying the phases. Full dependence on the two lists remains possible.

## Moving two labels and testing independent changes

The [two-label mixing calculation](paper/pairs.pdf) uses the endpoint inverse without dropping the difference term. Two changes of basis turn the bounded part of each response into a rotation. Negating its second output gives a reflection. Applying the real-part estimate to the two eigenspaces bounds each change by a sum in the other row. Using all linear combinations makes it possible to assign two positive matrix weights. The [tables](checks/pairs/README.md) verify this for both arrangements.

We tried splitting a general rotation into two equal rotations, using one system of inner products across both steps. The numerical search left negative eigenvalues for a range of full angles. Separately, we tested three coordinate systems at once, with the endpoint, 01 and 10 bases on each side. The simple identities for unitary changes between all three led to an indefinite trial matrix. Both tests are inconclusive. A fourth-degree mixed-vector calculation with additional local variations still permitted numerical data at the current upper endpoint. They have no known realization as a strategy.

There is also a specific loss when the involution in the [symmetric formula](paper/schmidt.pdf#page=4) is chosen independently of the gate. In that formula $W=U^\top S U$, $K=\operatorname{Tr}_1 U/2$ and $S$ swaps two qubits. Write $M=I_2\otimes X$, $P=I_2\otimes K$ and $g=4/(s-1)$. Before subtracting the endpoint disagreement, the quantity to bound by $s$ for $\|X\|=1$ is

$$
 \langle WM,M\Gamma W\rangle+2g\left(\|KX\|^2+
 \langle P^\top S P M,M\Gamma W\rangle\right).
$$

Here $\Gamma$ transposes the first qubit only. Keep $W$ on the left of the first inner product and replace the two occurrences of $\Gamma W$ by $\Gamma W'$ with a freely chosen symmetric involution of the same signature. This fails even for rank one.

Take private dimension two, $X=hh^\top$ for the first coordinate vector $h$ of the four-dimensional remaining input, and $v_i=|i\rangle\otimes(|00\rangle+|11\rangle)/\sqrt2$. We have $\langle v_i,Sv_j\rangle=\delta_{ij}/2$. Choose $U$ mapping $|i\rangle\otimes h$ to $(8v_i+3Sv_i)/\sqrt{97}$ and complete these orthonormal columns. Take $W'$ diagonal, positive on both of these input coordinates, with six positive and two negative signs in all. Then $M\Gamma W'=M$. The three terms inside the comparison, before the factors $2g$, are $169/97,361/388,361/388$. Their weighted sum is $(169+361g)/97>5.289>s$. This uses $s<5.19705$ and gives a failure only of the modified comparison. The original game uses the same $W$ in all three places.

## What the five angle terms measure

In [equation (39)](paper/cosines.pdf#page=15) only matrices 7, 8, 9, 11 and 14 use the cutoff $1/4$. They involve the residual label space after the common directions are removed. Simply replacing this cutoff by one keeps the hypotheses true but changes the coefficient identity. For a unit residual direction at $45$ degrees the matching and mismatching masses are both $1/2$. The scalar comparison in (22) is then $1/8-3/8=-1/4$. This shows where the proof can lose positivity. The example does not violate the score bound. The [physical tests](checks/cosines/physical.py) include further inputs outside the hypotheses.

The private projection in (36) depends on the label. Dropping the projection or treating all the projections as a single joint measurement would discard a required relation. We tried retaining the two insertion orders of the computational readouts and imposing consistency of Gram matrices across the four settings. The numerical comparison still had a positive excess at the cubic value. A second search retained private matrices at every address shift in the four-projection model. This also allowed an excess in the relaxation. Neither search supplies a strategy. For a strict improvement one would need the five angle terms to sum to less than $-\Delta/2000$ and pay for all the other positive terms as well.

## Channels and the choice of implementation

The angle restriction in [the readout bound](paper/readouts.pdf) concerns a unitary implementation. Two implementations can agree on the input space and act differently on the remaining vectors. Testing just one completion therefore cannot certify failure. Conversely, a joint measurement of the original bits controls only the diagonal entries. The [plane example](checks/dilation/plane.json) passes the joint measurement test and fails the required angle condition. Its coherence between the two mixed outcomes is too large.

[The channel criterion](paper/realizations.pdf) retains this coherence and splits the angle constraint into three overlapping Gram matrices. In the [implementation](checks/dilation/README.md), a numerical search suggests a feasible point and an upper bound. Near a singular face a rounded point can lose positivity. The verifier tests the rational matrices exactly, and an interval reaching one can leave feasibility unresolved. The universal perturbation estimate applies only to triples with a joint measurement of the original bits. The estimate alone cannot transfer the sharp score to the unrestricted game.

## Why a plane witness alone is insufficient

In the [trace comparison](paper/transfers.pdf), let $P=I_2$, $S$ be the projection onto $e_1$, and $a=(e_1+e_2)/\sqrt2$. The lengths $\|Pa\|$ and $\|Sa\|$ differ. Yet $Sa/\|Sa\|$ already belongs to the range of $P$. Charging a positive projection error on this single vector from the difference of the lengths would be invalid. The remaining dimension contributes to the total projection error. Sections 5 and 6 keep both orthonormal bases, which allows the two Bessel estimates to account for that contribution. Restricting the positive matrix to a contraction changes the sharp coefficient at $w=0.211$ from about $0.9673$ to $0.7824$.

We also tested a larger quadratic comparison on perturbations of the accepted records. The numerical search left a negative eigenvalue and supplied neither an exact certificate nor a game strategy. The [fixed-input calculation](checks/transfers/README.md) instead bounds the endpoint contribution for specified matrices, and computes the transpose correction on a feasible witness. To disprove the cubic bound the correction must be included. To prove it one must control all inputs, including those with no small commuting approximation.

## Why separate optimality does not finish the problem

For the [three-cycle responses](paper/decoders.pdf), changing the state alone cannot help at the canonical top eigenvector. With that state held fixed at uniform weights, even changing the two players’ channels together cannot improve a single question. This is stronger than stationarity under a perturbation of one gate.

Section 8 gives a test of the inference from these two facts to joint optimality. On an explicit interval of positive paired weights both facts hold, yet a state with different responses and just two qubits per player beats the cycle. This example concerns other distributions. A uniform proof must still address changes of the input together with the channels.

The [fixed-state checker](checks/decoders/README.md) allows all 22 positive amplitudes on the given support to vary independently. A failed sufficient inequality alone is inconclusive. The program distinguishes this outcome from an explicit improvement.
