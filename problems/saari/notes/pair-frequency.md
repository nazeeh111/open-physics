# The velocity bound uses the fastest actual pair frequency

**Theorem proposed for review.** For each fixed finite number $N\ge2$ of strictly positive masses there is a constant $C_N$ such that at every instant of a three-dimensional Newtonian solution with constant scalar inertia on a collision-free interval of positive duration,
$$
 \max_{i<j}\frac{|v_i-v_j|}{r_{ij}}\le C_N\Omega,\qquad
 \Omega^2=\max_{i<j}\frac{G(m_i+m_j)}{r_{ij}^3}.
$$

Only local constancy of the positive potential $U$ is used. There is no prescribed bound on the ratio of masses or lengths. Both maxima are at the instant being tested. This sharpens the [bound using total mass](rate.md) when the tightest pair consists of two small bodies. It does **not** assert a speed bound for each pair in terms of that pair's own frequency.

The issue is that a rapidly passing light pair can be very small compared with the distance to another body. The effect of its internal force on one remote interaction can then exceed the pair's own potential scale. We work with the potential of **all** the other pairs together. Moving each force Jacobian to the other side of the mass inner product preserves an estimate on differences between nearby bodies. Antisymmetry then recovers the missing factor of the small length.

## 1. Conventions for the contradiction

Fix a time, called zero. Use units of mass $M$, time $1/\Omega$ and length $(GM/\Omega^2)^{1/3}$ so $G=M=\Omega=1$ in these units. Let $d_{ij}$ denote the resulting initial lengths, held fixed hereafter. In particular $m_k/d_{ik}^3\le1$ for $i\ne k$. If the bound fails, write $h$ for the reciprocal of the largest normalized rate and take a sequence with $h\to0$. Work with actual centered positions and velocities. They need not be bounded in these units.

As in [the finite derivative construction](contact.md), strictly positive masses, the distance and reciprocal equations, the chosen normalization, and local constancy of $U$ are semialgebraic conditions on initial data. For the last assertion use the polynomial lift with derivatives of $U-U(0)$, whose ideal is finitely generated. For the rate add $h>0$ and the finite inequalities $h^2|v_i-v_j|^2\le d_{ij}^2$ with at least one equality. Choose the data semialgebraically over all sufficiently small $h>0$, possible by projection onto the line and semialgebraic choice. The one-variable Puiseux theorem after a common power substitution gives convergent Laurent series for every initial parameter, with $h=u^p$ for an integer $p>0$ and $u\to0^+$. This argument permits poles of the original positions.

Call a scalar or vector coefficient bounded when its order in $u$ is nonnegative. Set
$$
  n_{ij}=(q_i(0)-q_j(0))/d_{ij},\qquad
  b_{ij}=h(v_i(0)-v_j(0))/d_{ij},\qquad w_{ij}=m_i m_j/d_{ij}.
$$
All $n_{ij},b_{ij}$ are bounded with $|n_{ij}|=1$, $|b_{ij}|\le1$. An edge is fast if the limit of $b_{ij}$ is nonzero, slow otherwise. There is at least one fast edge. Write $F,H$ for the fast and slow graphs. They have the following compatibility property.
$$
 d_{ij}=o(d_{ik})\quad\Longrightarrow\quad
 ik\text{ and }jk\text{ belong to the same graph}.                  \tag{1}
$$
Indeed $d_{jk}/d_{ik}\to1$ and $b_{ik}-(d_{jk}/d_{ik})b_{jk}=(d_{ij}/d_{ik})b_{ij}$.

The new time is $s=t/h$. We use only formal Taylor series at $s=0$ with coefficients in the real Laurent series field in $u$. Each coefficient comes from differentiating at the chosen instant. No uniform time of convergence is assumed.

## 2. A bound on pair differences

For a graph $D$ let
$$
 U_D(X)=\sum_{ij\in D,\ i<j}\frac{m_i m_j}{|X_i-X_j|},\qquad
 A_D(X)_i=-\sum_{k:\,ik\in D}m_k f(X_i-X_k),\qquad
 f(x)=x/|x|^3 .
$$
The field $A_D$ is the gradient of $U_D$ for the mass inner product. In particular its derivative is self-adjoint in that inner product.

Call an array $T$ controlled on a graph $E$ if for every $ij\in E$ the quotient $(T_i-T_j)/d_{ij}$ is bounded. Write $E_*$ for the complete graph. The following observation holds for $D=E_*,F,H$, using (1). If $E$ is either $D$ or $E_*$ and $T_1,\ldots,T_l$ are controlled on $E$, then so is
$$
       D^l A_D(q(0))[T_1,\ldots,T_l]\qquad(l\ge0),              \tag{2}
$$
where the superscript denotes the ordinary spatial derivative. At $l=0$ the assertion concerns the force itself.

To prove (2) subtract the terms at $i,j$ and fix a source $k$. For an active edge $ik$ its contribution before subtraction is $O(m_k/d_{ik}^2)=O(d_{ik})$ by homogeneity and the assumed difference bounds. Whenever $d_{ik}=O(d_{ij})$, the triangle inequality gives the same order estimate at $j$, including the case of an absent term. A source equal to an endpoint causes no problem. Otherwise $d_{ij}=o(d_{ik})$ by the Laurent expansions. The two source edges have matching status. If present, express both contributions using the same scale $d_{ik}$. For instance the term at $i$ uses
$$
 \frac{m_k}{d_{ik}^2}\,
 D^l f\left(\frac{q_i-q_k}{d_{ik}}\right)
 \left[\frac{T_{1,i}-T_{1,k}}{d_{ik}},\ldots,
       \frac{T_{l,i}-T_{l,k}}{d_{ik}}\right]
$$
up to sign. On replacing $i$ with $j$ all arguments change by $O(d_{ij}/d_{ik})$. They stay bounded with the position arguments near a common limiting unit vector. Analyticity gives a difference of order $O(m_k d_{ij}/d_{ik}^3)=O(d_{ij})$. This proves (2).

Consequently if $X(s)$ has initial value $q(0)$ and all positive-order Taylor coefficients controlled on $E$, the coefficients of $A_D(X(s))$ are controlled there as well. Every coefficient of the Jacobian $D A_D(X(s))$ takes controlled arrays to controlled arrays. Both statements follow by finite Taylor expansion at each $s$ order. The conclusions persist under integration in a scalar interpolation parameter when the coefficients are polynomial in that parameter with controlled coefficients, by applying (2) separately to the finitely many multilinear terms.

## 3. Removing the fast forces

Write $q$ for the actual motion in time $s$ and $Q$ for the solution with the fast forces deleted and identical initial values and derivatives. Thus
$$
      q''=h^2(A_H(q)+A_F(q)),\qquad Q''=h^2 A_H(Q) .
$$
By (2) all Taylor coefficients of both motions are controlled on $E_*$. The normalized displacements of the actual motion have limiting Taylor series $n_{ij}(0)+s b_{ij}(0)$, since every coefficient from the second onward has the factor $h^2$ times a bounded normalized difference. Here $(0)$ on $n,b$ denotes the endpoint in $u$.

If there are slow edges take an integer $c>0$ no larger than $p$ or any positive finite order of a slow $b_{ij}$. In the rescaled variable $\sigma=u^c s$ the initial derivative of $Q$ is controlled on $H$, and the force equation has factor $u^{2p-2c}$. Applying (2) on $H$ itself proves inductively that every $\sigma$ coefficient of $Q$ is controlled on $H$. Hence for $ij\in H$ the coefficient of $s^n$ in $(Q_i-Q_j)/d_{ij}$ has order at least $cn$. The same is true for its reciprocal norm by Taylor expansion around the initial unit vector. It follows that **at any fixed order in $u$**, the coefficient of $U_H(Q)$ is a polynomial in $s$. The statement is automatic if $H$ is empty.

## 4. The adjoint estimate

Put $\Delta=q-Q$ and
$$
 B(s)=\int_0^1 D A_H(Q+\theta\Delta)\,d\theta,\qquad
 G(s)=\int_0^1 A_H(Q+\theta\Delta)\,d\theta.
$$
These integrals can be taken coefficientwise in $s$. The Taylor expansion about the common initial value is polynomial in $\theta$ at every degree. We have the exact identities
$$
 \Delta''=h^2(B\Delta+A_F(q)),\qquad
 U_H(q)-U_H(Q)=\langle G,\Delta\rangle_m,\qquad
 \Delta(0)=\Delta'(0)=0 .
$$
Every coefficient of $G$ is controlled on the complete graph. Each coefficient of $B$ is self-adjoint and sends arrays controlled on the complete graph to such arrays.

Let $R$ be the smallest order of the $w_{ij}$ on fast edges. For any controlled array $T$ on the complete graph and each Taylor coefficient $[s^n]A_F(q)$,
$$
       \operatorname{ord}\langle T,[s^n]A_F(q)\rangle_m\ge R .
$$
Indeed sum by pairs. The summand before taking $[s^n]$ is $-m_i m_j(T_i-T_j)\cdot f(q_i-q_j)$. The difference in $T$ is $O(d_{ij})$ and the indicated coefficient of $f$ is $O(d_{ij}^{-2})$ by the controlled Taylor bounds. This is the desired factor $w_{ij}$.

It follows by induction that $\operatorname{ord}\langle T,[s^n]\Delta\rangle_m\ge R+2p$ for every such $T$ and all $n$. For the induction step, in each convolution term move the coefficient of $B$ across the inner product. It takes $T$ to another controlled array, so the induction hypothesis applies. The direct forcing has order at least $R$ after pairing, and the equation contributes the factor $h^2$. Applying this conclusion to all coefficients of $G$ gives
$$
             \operatorname{ord}[s^n](U_H(q)-U_H(Q))\ge R+2p
                 \quad\text{for every }n .
$$

## 5. A polynomial cannot cancel the surviving reciprocal sum

The order $R$ coefficient of the entire potential is now a polynomial in $s$ plus the sum
$$
         \sum_{\substack{ij\in F,\ i<j\\\operatorname{ord} w_{ij}=R}}
           c_{ij}\big|n_{ij}(0)+s b_{ij}(0)\big|^{-1},
$$
where $c_{ij}$ is the positive leading coefficient of $w_{ij}$. Constancy of potential makes this sum equal to a polynomial as a formal Taylor series, hence as an analytic germ. A first zero of a denominator on the positive real half-line would make this positive sum diverge while the polynomial stays finite. In the absence of such a zero the identity continues to positive infinity. Every term tends to zero since $b_{ij}(0)\ne0$. The polynomial would vanish identically, contradicting positivity at zero.

This proves the asserted estimate. In particular the fastest relative motion must be supported by a pair whose total mass and separation give a comparable or larger gravitational frequency. The supporting pair and the fastest-moving pair need not coincide.
