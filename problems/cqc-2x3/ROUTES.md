# Methods and limitations of the earlier estimates

The [current proof](paper/cover.pdf) handles all states by retaining two information losses and verifying matrix and scalar comparisons on a cover of the two absolute qubit means. It bypasses the stationary equation below. This history records what the earlier tests could establish separately. References to a violation describe necessary conditions under that hypothetical assumption.

Use $G=I(A:B)-I(Z:Q)-I(X:R)$ in nats on this page. The sign is unchanged in bits. Write $\alpha=\rho_A$ and $\tau=\rho_B$. The theorem numbers below refer to the [paper](paper/complementary.pdf).

## A necessary equation

Suppose that $G$ is negative somewhere. Continuity on the compact state space gives a negative minimum. Theorem 18.1 and Corollary 22.2 force every state attaining such a minimum to have full rank and all twelve joint probabilities strictly positive. The singular case analysis uses the coefficient of the entropy of a new small eigenvalue. It also keeps the terms from new small outcome probabilities. The plane left by this analysis is the span of one measured ray from each basis on the qutrit. A separate inequality applies on that entire plane.

For a measurement table $p_{ij}$ let $L$ be the matrix diagonal in the corresponding product basis with entries $\log(p_{ij}/(p_i p_j))$, using the two marginals of that table. At a negative minimum the first variation gives

```math
\log\rho=\log(\alpha\otimes\tau)+L_Q+L_R+G\,\mathbf1.
```

In particular $\operatorname{Tr}\exp(\log(\alpha\otimes\tau)+L_Q+L_R)=e^{-G}>1$. Both likelihoods must be those of the same state. Bounding this trace by one for all remaining stationary states would prove the conjecture, including for states of lower rank. The direct argument does not need such a bound.

Theorem 20.1 rules out commutation of the qutrit marginal with either diagonal matrix of conditional means. Corollary 23.2 requires three distinct conditional means in at least one table. Theorems 24.1 and 24.2 exclude a uniform qutrit readout and any qutrit probability at least $7/10$. The unrestricted condition in Theorem 1.1 and the sign test in Proposition 5.1 give further restrictions. Section 21 gives a sufficient test using the two tables and the qubit marginal. To apply it with tables alone one would have to cover every compatible qubit marginal. We have no proof that the matrices it requires can always be chosen.

## Additional restrictions from the second paper

Fix the qubit setting $X$. Put $r=I(X:R)$ and $q=I(X:Q)$. The [weighted qutrit theorem](paper/exclusion.pdf) applies to the *same* conditional qutrit ensemble for both terms. Section 5 combines it with the qubit bound. A strict violation would require

```math
q<\frac{r}{(\sqrt3-\sqrt{2(1-c_*)})^2},
\qquad c_*\simeq0.790676.
```

This must also hold with $r=I(Z:Q)$ and $q=I(Z:R)$. The multiplier is about $0.849424$. The bounds allow both crossed informations to be small. In Section 6, a sharp Jordan product estimate with skew information gives an additional test. Its entropy bound contains an additive qubit correction. Already on product states with two nonzero biases and zero unmeasured Pauli mean, the correction can exceed the lower bound. A proof still has to account for the simultaneous constraints on both tables.

## The commutator term

With $r,q$ as above, use nats, $\tau=\rho_B$, $x=\operatorname{Tr}\rho_A X$ and $D_X=\operatorname{Tr}_A((X\otimes\mathbf 1)\rho_{AB})$. Put $J_Q=I(A:Q)-I(Z:Q)-I(X:Q)$. For $|x|<1$, [Section 5 of the third paper](paper/roots.pdf) gives

```math
G\ \ge\ J_Q+\sup_{a,b\ge0,\ L(a,b)=1}(ar+bq)-r+
  \frac{7}{48}\frac{\lVert[D_X,\tau]\rVert_2^2}{1-x^2},
\quad L(a,b)=\frac{a+b+\sqrt{(a-b)^2+4ab/3}}2 .
```

Here $G=(\ln 2)G_2$ for the information gap $G_2$ in bits, and $\lVert\cdot\rVert_2$ is the Hilbert–Schmidt norm. Section 6 and its [interval calculation](checks/roots/example.py) exhibit a full-rank state where the last term changes the sign of this lower bound. For $3q\le r$ the supremum is exactly $r$. The commutator term may be too small to cover a negative $J_Q$. The two settings need to be controlled jointly to conclude the general sign by this method.

## The remaining range after the conditional mean tests

Use $m_X=\operatorname{Tr}\alpha X$, $d_X=\max_i|\mathbb E[X\mid R=i]-m_X|$ over occupied columns, and define $m_Z,d_Z$ with $Q$. For any violation the [fourth paper](paper/signals.pdf) requires all of the following.

* $\max(|m_X|,|m_Z|)<1-10^{-8}$.
* $\max(|m_X|,|m_Z|,d_X,d_Z)>1/10$.
* $\max(d_X,d_Z)>10^{-14}$.
* At least one of $d_X>10^{-6}(1-m_X^2)$ or $d_Z>10^{-6}(1-m_Z^2)$ holds.

The sharp $1/9$ estimate in Theorem 2.1 holds without a cutoff. The fourth-order contribution to the trace bound is controlled by this inequality. The higher terms were bounded on the specified range. The majorant used there cannot simply be evaluated at unit signal strength, since its generating function has a pole at $1/2$. A new global estimate or a different argument is needed.

## A restriction on the two qubit biases

A violation must have $0<|m_X|, |m_Z|$ and $|m_X|+|m_Z|<6/5$. The [fifth paper](paper/biases.pdf) pairs the two quadratic contributions to the information losses and integrates a threshold bound against the remaining entropy curvature. The resulting function in equation (12) has a supporting plane at every interior point with coordinate sum at least $6/5$. Two independent integer calculations check the scalar assertion.

At $m_X=m_Z=2/5$ the second derivative in one coordinate is strictly negative. Thus extending that same supporting-plane argument to every mean would be false. This failure concerns the auxiliary function. The two conditional ensembles of a physical state cannot be chosen independently.

## Both readouts close to uniform

The [earlier estimate](paper/central.pdf) requires $\max(|m_X|,|m_Z|)>1/10$ for any violation, regardless of the conditional deviations. The proof uses the second moment of the information lost in measuring the qutrit. A quadratic polynomial in the parameter of the inverse logarithmic mean gives a mixed term coupling the two bases. The operator inequality in Lemma 5.1 is valid for arbitrary real spectra. The scalar bounds in Section 4 and the final allocation of the skew information in Section 6 only prove the desired sign on the stated square. The [mixed moments paper](paper/moments.pdf) extends the sign to the larger square $\max(|m_X|,|m_Z|)\le 1/5$. It uses the mixed moment $\mathbb E_R(u^2v)$ of the two conditional coordinates in the same table and translates the odd test by a multiple of the centered matched observable. An [independent expansion](checks/moments/operator_verify.py) checks all 16 ordered vertex pairs. The singular extension uses the boundedness of conditional means at columns whose masses tend to zero.

Outside the larger square we do not have the parameter bounds or skew information estimates of Proposition 4.1. For instance $3h(1/2)>1.025$ by the first two terms of its series. Lemma 5.1 applies for arbitrary real means only with the stated bounds on its other parameters. It cannot by itself justify substituting the entropy parameters at a general state.

## Extending the variational test

[Proposition 2.1](paper/odd.pdf) allows an odd Hermitian term $rJ$ in the trial matrix, and a function of the second matched observable in the next variation. In each order one needs a scalar lower bound on the whole disk of conditional Bloch coordinates. The chosen scalar functions determine the linear and quadratic costs in the operator estimate. It is the sum after matching these coefficients that must be nonnegative.

Write $0\le x\le z$ for the sorted absolute qubit means. The [three tests](README.md#three-tests-on-the-qubit-means), the zero-mean result and the [bias threshold](paper/biases.pdf) leave only
$$0<x\le z,\qquad 1/4<z<0.9995,\qquad x+z<6/5,$$
outside the closed region $0.478\le(x+z)/2\le0.481$, $z-x\le0.05$. Other tests exclude further states. For instance, the new tests do not decide the sign from $x=z=0.35$ alone. To use this route for the remaining means, the scalar and matrix bounds must hold with compatible choices of parameters. The finite identities alone do not control the change of scalar minorant as the means vary.

## Why optimizing the separate laws falls short

Theorem 1.2 of the [revised fifth paper](paper/biases.pdf) rules out excesses of $1/300$ bit or more. It allows mixtures of the paired quadratic estimates, splits the remaining curvature between two threshold comparisons, and checks 34 pairs of affine lower bounds. The estimates apply without conditions on the measured means.

At $m_X=m_Z=593933/1450000$, Proposition 7.1 gives two three-point laws on the disk with those means. For every allowed choice of mixture and threshold weights the right side of equation (18), divided by $2\log 2$, is strictly below $-2/625$ bit. The calculation permits any finite number of quadratic terms and arbitrary threshold cuts. Merely refining the parameter grid will therefore leave a gap if these laws are admitted.

The constraint missing from this relaxation can be tested directly. If the laws were physical, conditioning on $Z=-1$ would force $p(Q_0)-p(R_2)>7/8$ in the same qutrit state. The largest eigenvalue of $Q_0-R_2$ is $\sqrt{2/3}<7/8$. This rules out the pair, without giving the sign on all compatible pairs. [Exact checks and controls](checks/biases/README.md)

## Restrictions on the qutrit marginal

A violation requires $\operatorname{Tr}\tau^2>27/80$ and at least one qutrit outcome probability differing from $1/3$ by more than $1/75$. More precisely, it must fail both tests (2) and (3) in [the qutrit marginal paper](paper/marginal.pdf). The estimates apply to the state itself, including at singular marginals.

Proposition 3.1 controls the ratios of crossed to matched standard deviations under the two tests. The [plane example in Section 7](paper/complementary.pdf) of the first paper shows the obstacle beyond them. Its qutrit probabilities are $1/2,1/4,1/4$ up to order in both bases. The loss of the matched label information is zero and both crossed Jensen differences are negative. Each ratio of standard deviations equals $1/3$, exceeding both cutoffs in Proposition 3.1. The actual gap is positive. The proof still needs another estimate for states where neither ratio can be made small. [Reproducible calculation](checks/anc/obstruction.py)

## Two variances for one qubit observable

For a violation, both qubit means are nonzero. Set $V(X:M)=\operatorname{Var}(\mathbb E[X\mid M])$ for $M=Q,R$. Each of the two qutrit laws must have $s_M>1/500000$ in the notation of [the one-readout paper](paper/balance.pdf). In particular one probability in each law must be more than $10^{-6}$ from $1/3$. A positive maximum must also satisfy

```math
\frac{\min_i\Pr(Q=i)}{360^2}<\frac{V(X:Q)}{V(X:R)}\le\frac{500}{393}
```

and the exchanged condition for $Z$. The upper bound follows from the metric loss and the qubit curvature estimate. The lower bound uses the two conditional tables at a common supporting plane. Neither excludes the rank-four obstruction in Section 7 of the original paper. Its variance ratios are both $1/9$, and both laws have probabilities $1/2,1/4,1/4$. The gap of that state is positive. The unresolved step is to control both measurement losses when the two conditional deviations are comparable.

## Checks on stronger candidate arguments

1. **Omitting the crossed data processing loss.** Section 7 gives a state of rank four on the span of two measured qutrit rays. Both direct crossed lower bounds lie between $-0.00001429$ and $-0.00001428$, even though $0.0011856<G<0.0011857$. Another measurement direction gives a positive lower bound. The two exact zero eigenvalues of the state are outside its specified support. The [rational verifier](checks/anc/obstruction.py) handles the four remaining eigenvalues through power sums.
2. **Extrapolating the Hessian at a product.** A small positive quadratic form at a product with fixed marginals does not by itself give a sign far away. Even monotonicity on straight lines from products fails. Section 14 compares two points on such a line using the fourth-order term in the gap.
3. **Adding inequalities for individual pairs of outcomes.** Theorem 15.1 charges one event from each basis. Adding the nine inequalities repeats the quantum cost nine times, and each classical term only three times.
4. **Comparing a derivative at each integration parameter.** A full-rank example below rejects this strengthening even when the second party is classical.

## A check with mixed conditional qubits

In the $R$ basis take three orthogonal classical records of weight $1/3$. On them put the respective qubit states $(\mathbf1+xX+zZ)/2$ with coordinates

```math
(x,z)=(92,7)/100,\quad (88,13)/100,\quad (90,10)/100.
```

All three squared lengths are below one. The six eigenvalues are $(1\pm\sqrt{x^2+z^2})/6$, so the state is positive definite and has trace one. Use $Q$ Fourier relative to $R$ and Pauli $Z,X$ on the qubit. The $Q$ law is uniform independently of the record. Replace every pair $(x,z)$ by $(v x,v z)$ for $0\le v\le 1$. Let $r=\sqrt{x^2+z^2}$ and $g(w)=\log 2-h((1+w)/2)$ for binary entropy $h$ in nats.

The gap on this path is the average of $g(vr)-g(vx)$ minus the same function evaluated at the **mean coordinates**. This follows by the direct sum entropy formula and independence in the first table. Its derivative at $v=1$ replaces $g(w)$ by $w\operatorname{arctanh}w$, whose integral representation has integrand $w^2/(1-t^2w^2)$ for $0\le t\le 1$. Hence the pointwise difference is the average of

```math
f_t(x,z)=\frac{x^2+z^2}{1-t^2(x^2+z^2)}-\frac{x^2}{1-t^2x^2}
```

minus $f_t(0.9,0.1)$. At $t=1$ it is exactly $-9034666975/2394410558688$, and it is negative also at $99/100$. Integration gives a positive derivative. The [exact calculation](experiments/derivative.py) bounds that derivative between $0.0007331119$ and $0.0007331120$, and the original gap between $0.0003744068$ and $0.0003744069$ nats. It sums 192 terms and bounds each tail by a geometric series. There is no violation here.

## What separate weights can prove

For each qubit label, apply [weighted qutrit information exclusion](paper/exclusion.pdf) to the qutrit ensemble with this common label. For each qutrit readout, the [new weighted qubit estimate](paper/hidden.pdf) bounds a weighted combination of its three Pauli informations. Theorem 2.1 characterizes the admissible nonnegative weights by a one-variable test on the largest two. Applying the two estimates to the same pinching inequality gives the bounds in Theorem 1.1. These apply without any bias restrictions.

There is a limitation even after optimizing the weights. Set the matched sum $M=1$, the crossed sum $C=0.4104$ and the third sum $Y_0=0$, splitting both nonzero sums equally between the two settings. For these formal values the bound from Section 3 is always below $0.966119$. The proven coefficient $10861/11242$ is within $10^{-5}$ of this ceiling. The [rational checks](checks/hidden/limitations.py) also give an upper bound strictly below one at $C/M=0.7249$ and $Y_0=0$. No claim is made that the test values are attained by a quantum state. This argument limits what follows from these separate inequalities alone.

Section 5 of the same paper proves a sharp bound for a discarded coordinate that retains another coordinate throughout. It strengthens the estimate for the third Pauli axis at unrestricted biases. The mixed term of either sign in the final conditional ensemble estimate still needs control.

## When both metric tests can fail

For $G_2=I(A:B)-I(X:R)-I(Z:Q)<0$, the centered qutrit blocks $N_X,N_Z$ in [the spectral paper](paper/separation.pdf) would span a real plane. On it the compression of the sum of the two measurement operators in the logarithmic mean metric would have trace greater than $1.735$. Thus the sum of the two largest eigenvalues of that operator must exceed $1.735$. Section 7 obtains this from two negative directions and the equal-weight information exclusion bound.

The same section gives a limitation. Take a qutrit support spanned by one ray from each measured basis, with the marginal along the bisector of the two signed axes and eigenvalues $(0.6985,0.3015,0)$. Both weighted norms exceed one. A rational estimate makes the two determinants strictly less than $-1/20000$. Nevertheless the [support-plane theorem](paper/complementary.pdf) in Section 22 gives the desired sign. The two norm tests lose information about which perturbations are compatible with the same state. Extending them to every marginal would require a stronger input.

## A lower bound with an unspecified complementary basis

[Theorem 4.1](paper/square.pdf) adds a computable correction to $I(A:R)-I(X:R)-I(Z:R)$. The [two integer Gram certificates](checks/square/README.md) bound a local least eigenvalue cost. They make it possible to omit $Q$ entirely. Any violation has to survive all three weights and the exchanged settings. In Section 6, the best of those six lower bounds is below $-0.002051$ bits on a state whose true gap exceeds $0.18378$ bits. This is a failure of sufficiency. It rules out a proof by these tests alone.

There is a second limitation. The ratio of the intermediate pair estimate to the cost has infimum $2-\sqrt2$. Section 5 bounds the corresponding infimum for the entropy loss in nats between $2-\sqrt2$ and $3-\sqrt5$. A [rational example](checks/square/obstruction.py) yields a ratio below $0.765$.

## Arbitrary orientation on the leading qutrit plane

[Theorem 1.1](paper/twin.pdf) controls two binary entropy losses on the leading spectral plane. The dependence on the binary signal survives the reduction to two spatial matrices. The [certified covers](checks/twin/README.md) check both endpoints in each of nine closed parameter ranges. Section 9 tests the advantage on states where either exact crossed bound and both metric tests are negative.

With a positive third eigenvalue the off-diagonal terms between the plane and its orthogonal line carry a logarithmic cost. Section 7 uses a bound of $650$ from each of two endpoint intervals. For comparable eigenvalues that estimate is unavailable. The separate direct sum argument also loses its sign when $|\sum_i p_i x_i z_i|<|xz|$. A qutrit marginal of full rank is now necessary for a violation. This test alone also leaves singular joint states with that marginal.

## Using both likelihoods in a fourth power

The [fourth-power paper](paper/rotation.pdf) bounds the trace exponential from the first section of this page by a weighted average of traces. Throughout the [band of qubit marginals](README.md#a-band-with-no-qutrit-restrictions), order the settings so $x\ge z$. Theorem 1.2 then proves the upper bound one even with the second centering condition removed. The argument uses a common qutrit matrix and compares a two-by-two kernel to a polynomial in two diagonal qutrit observables. The band covers the means $593933/1450000$ from the obstruction above when the third Bloch coordinate has magnitude at most $1/500$.

The polynomial signs in Lemma 4.1 are independent of the qubit means. The revised proof interpolates in the average, the half-difference and the third qubit coordinate. At each vertex it can combine two of the three polynomial comparisons before checking the angular estimate. This covers the full band, including its edges. To extend it further, one needs an angular comparison and a compatible skew estimate such as Lemma 5.2, with interpolation errors bounded as in Lemma 5.1. The supplied [certificates](checks/rotation/README.md) prove these requirements on the band. Failure of a comparison at other parameters would leave the trace and entropy questions distinct.

## A logarithmic weight and the set of line orientations

[Theorem 1.1 on mixing](paper/flag.pdf) is sharp already for a binary first register and fixed classical second marginals. Applying it to two different tables need not be jointly sharp on any physical state. In Theorem 5.2 the fraction of lines for which the exact weight test can fail is asymptotic to a finite positive constant times $p^{1+c_*}/\log(1/p)$ as the plane probability $p$ tends to zero. This is an estimate on the test, and leaves open whether any of those states violates the inequality.

For an arbitrary splitting, (20) compares the entropy increase from deleting the off-diagonal block with the entropy of a single binary matrix. Equation (21) bounds the changes to the measured tables by trace distance. A proof using just these bounds would need a choice of line that makes at least one lower bound nonnegative. A negative right side alone is inconclusive.

## Joint eigenvalues and the entropy of the qutrit

[The joint spectral estimate](paper/tail.pdf) optimizes $\mathcal D=S(AB)+M-S(A)$ at fixed mass $e$ outside the first two eigenvalues. The independent bound on this objective is already close to optimal when $e=0$. The state proving $C(0)>1.3692666670$ has qutrit entropy above $1.5771$ bits. At the other extreme a product of two pure states has $e=0$ and $\mathcal D=S(B)=0$. Thus even the exact value of $C(0)$ would fail as a uniform upper bound by the entropy of each individual qutrit marginal.

A way to strengthen the test would be to retain the qutrit marginal in the two grouped variational estimates of Lemma 2.1. One needs the joint control $\mathcal D(\rho)\le S(\rho_B)$, including near products where the gap is zero. The first-variation formula in Theorem 1.2 applies to the maximum of $\mathcal D$ alone.

## What the purification bound leaves open

The [variational approach](#extending-the-variational-test) led to a proof by a different method. The following limitation still applies to the purification bound. Equations (2)–(4) of [Complementary correlations near a pure marginal](paper/lift.pdf) are in bits. For fixed smaller qubit eigenvalue $q>0$ and $0<d<q$ the error in $G_2-h_2(d)+h_2(e)$ has magnitude at most $d\log_2(16\exp(1)/q)$. The dominant terms can cancel when $e$ approaches $d$. For a product $\alpha\otimes\operatorname{diag}(1-d,d,0)$ with $0<d<q$, the leading two joint eigenvalues sum to $1-d$ and $G_2=0$. The negative lower bound in (2) therefore cannot certify a violation.

A strict counterexample of any rank would refute the conjecture. For a proof it suffices to exclude the remaining rank-six minimizers from the stationary equation above. The trace exponential there depends on the same state through both the marginals and the conditional means. A failure of an estimate with free parameters does not produce such a state. The five spectral tests supplement the high-entropy, plane and measurement restrictions. They do not cover the full stationary set.
