# Equal masses on the inner triple exclude a star of maximal lengths

Use [the star of maximal poles calculation](star-reduction.md). Here we allow **any positive mass on the outside body**, and assume the three inner masses coincide. Normalize these to one. The proof below supplements that calculation in the places where it uses algebraic independence. In particular, it establishes the case of four equal masses for this pole pattern only.

Write $z$ for the reciprocal pole scale, with order one, $X$ for the centered internal position matrix on an orthonormal label plane, and $w$ for the outside position relative to the triangle center. We use the notation and equations (1)–(8) of the cited calculation. The normalized leading internal positions lie on one null line, and $w_*=(zw)_0$ spans a second null line pairing nontrivially with the first. All three inner limiting position coefficients are nonzero because the three outside edges have maximal pole order.

## No vanishing internal length

In the notation of that calculation, the case $r<e$ with $e>0$ uses no algebraic independence. Let $r=e>0$, and put $t=3e/2$. The scaled product estimates used in (2) also hold here if the leading internal force matrix $L$ is scalar. Indeed the inner Gram is $O(z^{2e})$, and $(z^tX')^T(z^tX')=O(z^{2e})$ by differentiating the Gram twice and using the force. To bound the skew part of $X^TX'$, choose an internal column $u$ with nonzero normalized limit. In the plane of $u,w$, the inverse Gram matrix has first diagonal entry $O(z^4)$, off-diagonal entry $O(z^2)$, and second diagonal entry $O(z^{4+2e})$. This uses bounded $w^2$ by inertia. Both the other column and $z^t u'$ have products with $u,w$ of orders at least $2e,-2$, respectively. Their projections therefore have squares and mutual product $O(z^{2e})$. Their normal components are $O(z^e)$. This bounds their full pairing, and differentiation of the original Gram bounds the opposite mixed pairing. Thus the scaled equations hold also in this scalar case.

Let $x,y,q$ be the three nonzero leading inner reciprocals. We have $x+y+q=0$. Write $p=xy+xq+yq$, $b=xyq\ne0$. Then $\operatorname{tr}G$ is proportional to $p^2/b^2$, $\operatorname{tr}L=6b$, and $\det L=3(p^3+3b^2)$.

If $s=(z^t z'/z)_0=0$, the preceding star calculation gives $\det L=0$, commutation with $G$, and $\operatorname{tr}(GL)=0$. Since $\operatorname{tr} L\ne0$, the two eigenvalues are distinct and $G$ is singular. The vanishing triangle Gram determinant requires a signed sum of $1/x,1/y,1/q$ to vanish. With all signs alike this gives $p=0$, impossible. With one sign different we may assume $1/x+1/y=1/q$. Then $xy=-q^2$, $p=-2q^2$, $b=-q^3$, again contradicting $p^3+3b^2=0$.

If $s\ne0$, the trace relation (3) requires $\operatorname{tr}G=0$, so $p=0$. Thus $x,y,q$ have equal cubes and $L=\lambda\,\mathrm{Id}$ is scalar. Formula (4) gives $\lambda/s^2<0$. But equations (2) then force $\lambda/s^2=e(t-e)>0$. In detail the second equation makes the first mixed matrix symmetric since $2e-t\ne0$. Substituting the first two equations in the third gives the stated factor times the nonzero matrix $G$. This excludes vanishing inner lengths.

The weak-pole exclusions in the star calculation use no algebraic independence. The remaining case has three inner units, clock $s=(z'/z)_0\ne0$, $w'=O(z^2)$, and $\lambda=-4s^2\ne0$ the eigenvalue on the leading inner mode. Cross products and ordinary scalar products below are complex bilinear. We may take the scalar derivative to be exactly $s z\,d/dz$ by integrating the regular part of the time differential as in [the four-pole argument](cycles.md).

## The limiting angular invariant for the nonsingular mode

For a scalar force or for distinct eigenvalues $\lambda,0$, we need the real invariant $\mathcal J=U|\mathbf L|^2$. In the latter case use the orthonormal internal eigenbasis, with first column $u$ carrying the nonzero leading mode and second column $v$ having zero normalized limit. Then
$$
 \mathcal J=U^3/\lambda .
 \tag{1}
$$
Here the ratio is invariant under any constant scaling of complex lengths preserving the equations after time rescaling. We justify (1), including the scalar case. When the force is scalar, choose a constant orthonormal basis whose first column has nonzero normalized limit. For either force the normal components of $u',v'$ in the plane of $u,w$ tend to zero. This is the projection argument in the star calculation, since $u''$ is asymptotically a multiple of $u$ up to a coefficient tending to zero times $v$ and a vanishing external force. If the leading normalized $v$ is nonzero, first subtract a constant multiple of $u$ to apply the projection estimate for the other column.

In this frame $u$ and $w$ have order $-1$, with squares bounded. Every inner column $b$ has decomposition $A u+B w+\xi n$ with $A=O(1), B=O(z^2), \xi=O(1)$, where $n$ is the unit normal. The same bounds hold for $b'$, with vanishing limiting normal component. The leading coefficient on $u$ in $b'$ is $-2s A_0$. If the force is scalar, $\xi\to0$ also, since the second column after subtraction has vanishing limiting velocity square but $\lambda\ne0$. For the eigenvalue-zero column the leading coefficient $A_0$ vanishes. In either case $b\times b'=o(z^{-1})$, since both leading plane components are parallel and the coefficient multiplying an order $-1$ term in a transverse component vanishes. The exterior angular contribution is $O(z)$. The conserved angular momentum therefore has no pole in this frame. Indeed a leading order $j\in(-1,0)$ would require $js$ to be the negative of a leading skew eigenvalue among $0,\pm s$. Its limit lies on the normal axis.

For each column carrying nonzero leading amplitude, the normal component of $b\times b'$ tends to a common signed $2is$ times the limiting square of that column. To see this, $b\cdot b'\to0$ and $u\times w/(u\cdot w)\to\pm i n$ give the assertion from the two plane coefficients, using $\xi\to0$. For a column with vanishing leading amplitude the limiting axial contribution is zero. Thus the limiting square of the total angular momentum is $\lambda$ times the square of the sum of nonzero-mode limiting squares. The potential equals $\operatorname{tr}(GL)$, which is $\lambda$ times this same sum. This proves (1).

## Nonscalar limiting force

The defective eigenvalue case is already excluded by the projection argument in the star calculation. Thus either the limiting Gram $G$ or the limiting force $L$ is singular.

**Singular Gram.** Use equations (7)–(9) there. Normalize the first signed length to one. In the resulting collinear data the other two signed lengths are $\pm t,\pm(t-1)$, with $t\ne0,1$. Put $f=\epsilon/t^3,\ g=\eta/(t-1)^3$, $\epsilon,\eta\in\{\pm1\}$, and take
$$
 E(t)=\epsilon(2-t)(t-1)^2+\eta(1+t)t^2+(1-2t)t^2(t-1)^2 .
$$
This is equation (9) after clearing denominators. For $(\epsilon,\eta)=(-1,1)$ the polynomial is $-(t-2)(t+1)(2t-1)(t^2-t+1)$. The first three factors would put an inner point at the triangle center in the leading mode, and the last gives a scalar force. Thus take one of the remaining choices $(1,1),(-1,-1),(1,-1)$. Put $\lambda=2+g+t(f-g)$, $\theta=2(1+f+g)-\lambda$, $r=\theta/\lambda$. The limiting nonzero mode has $\lambda\ne0$.

The test for any homogeneous first correction of order $0<j<1$ is
$$
 j^4+(4r-8)j^2+16(1-r)(2r+1)=0.
$$
After reduction to a rational function in $t$, its numerator has resultant with $E$, up to a nonzero factor,
$$
 (25j^4+40j^2-3248)
 (81j^8-108j^6-8784j^4-6720j^2+415744)^2.
$$
It has no root in this interval by the triangle inequality. Also $1-16r\ne0$ at every permitted root of $E$, by the nonzero resultant with its numerator. Thus the order-one argument in the star calculation forces $S_*=0$.

Here $S_*$ is the sum of the three leading signed outer reciprocals $b_i$, with $b_i^2=-1/(2p_i)$, where $p_i$ are the three nonzero centered entries of the leading mode. But $\sum p_i=0$ and $\sum b_i=0$ imply $\sum b_i^{-2}=0$, hence $\sum_{i<j}b_i b_j=0$ as in the first section. Consequently the $p_i$ are a common multiple of three distinct cube roots of unity. The ratio $t$ of their differences must satisfy $t^2-t+1=0$, which has no common root with any of the three polynomials $E$. This excludes the nonscalar collinear case.

**Singular force.** Use the direct unit coordinates of the star calculation, with limiting reciprocals $1,x,y$. Set $f=x^3, g=y^3$, $h=(1+x^{-2}-y^{-2})/2$. The two necessary equations are
$$
 f+g+fg=0,\qquad h(f-1)+(1-h)(1-g)+(h-x^{-2})(f-g)=0.
$$
Elimination gives the following alternatives. Either two of the three reciprocals coincide, or
$$
  2x^6+3x^4+2x^3+3x^2+2=0,\quad
  y=3x^5/2+x^4/2+7x^3/4+3x^2/4+3x/2-1/2 .
$$
In the second case $(1+x+y)^3/[2(1+f+g)]=-3/2$ by polynomial reduction. This contradicts (1). See [check_three.py](check_three.py) for these eliminations.

If two reciprocals coincide, relabel and rescale so $x=y$ and $x^3=-2$. Take orthonormal internal coordinates
$$
 u=(q_2-q_1)/\sqrt2,\qquad
 v=\sqrt{2/3}\,(q_3-(q_1+q_2)/2).
$$
Then $G=\operatorname{diag}(P,Q)$ and $L=\operatorname{diag}(0,\lambda)$, with
$$
 P=1/2,\quad Q=(2/3)(x^{-2}-1/4),\quad
 \lambda=3x^3=-6,\quad s^2=3/2 .
$$
The leading mixed position-velocity matrix is zero because the force is nonscalar. At a first order $0<j<1$, the trace and potential force the diagonal entries of the Gram variation $K$ to be zero. The force variation is then zero on the diagonal with off-diagonal entry $-9x^5 K_{12}/2$. Substituting in (7) of the star calculation, or in the third-derivative Gram equation, gives
$$
 (j^4+(2x^2-4)j^2+32-16x^2) K_{12}=0 .
$$
Since $x^2$ is irrational and $j$ rational, this excludes a nonzero correction. At order one in the scaling of (7), (8) gives $K_{22}=-S_*/2$, $K_{11}=3S_*/2$. The force entry
$$
 (L_K)_{11}=-\tfrac32(4 K_{11}+x^5(K_{11}+3K_{22})/2)=-9 S_*.
$$
The $11$ force from the outside vanishes at this order, since its effect in (7) has zero first row in the present basis. The diagonal equation therefore gives $s^2 K_{11}+2P(L_K)_{11}=0$, forcing $S_*=0$. But now the three $p_i$ have two equal entries, impossible by the preceding cube-root argument.

## Scalar limiting force

Rescale to make the first length one. The three limiting reciprocals are cube roots of unity, with nonzero sum. By (1) their sum cubed divided by 3 is real and nonnegative. If exactly two coincide, this number is nonzero purely imaginary. Therefore all coincide. Before scaling the common length is $3/U>0$, so this normalization can be taken real. We have $\lambda=3$, $s^2=-3/4$, $G=\tfrac12\mathrm{Id}$, $U=3$. The limiting inner inertia is one.

The leading inner mode is a centered equilateral complex label. Indeed its kernel is null for $G$, as the second column after subtraction has vanishing limiting square. Thus the three inner position vectors $x_i$ relative to their center satisfy
$$
 D_i=x_i\cdot w\sim c_i z^{-2},\qquad c_i=c\zeta^i,
$$
after relabeling, with $c\ne0$, $\zeta=e^{2\pi i/3}$. Let $b_i$ be the leading coefficients of $1/r_{i4}$ at order one.

There is no homogeneous first Gram correction of order $0<j<2$. For the details, write $K$ for the Gram variation. The normalized leading mixed matrix $B_0=\lim X^T X'/s$ is skew with eigenvalues $\pm1$, by the two opposite null plane components and $G=\tfrac12\mathrm{Id}$. The linearized force is
$$
 L_K=-\tfrac94(\operatorname{tr}K\,\mathrm{Id}+2K)
$$
by summing over the three equilateral directions. For the trace part the homogeneous Gram equation gives $j(j^2-4)$. On traceless matrices the operator is $j(j^2-10)K+12[K,B_0]$, where $[K,B_0]=KB_0-B_0K$. Its factors are $j(j^2-10)\pm24$, nonzero for $0<j<2$. One can see these equations directly from the third-derivative Gram identity (1) of [the full-rank note](full-star.md), dividing by $s^3$. The skew derivative equation determines the remaining mixed coefficient once $K$ is fixed.

This argument applies first for $j<1$, before the outside force enters. At order one the potential and inertia give $\sum b_i=0$, as in (8) of the star calculation. Thus $b_i=b\zeta^i$ with all signs alike after absorbing one sign in $b$. In particular $b_i^3=b^3$, so the leading outside force projected onto the internal plane is proportional to the internal positions. Its pairing with those positions or velocities contributes nothing at order one. Therefore the homogeneous test at order one applies too.

Here are details ensuring that no intervening fractional power enters below order two. A possible first Gram correction at order $1<j<2$ would give $L-3\,\mathrm{Id}=O(z^j)$. The equations for $D_i$ then give $D_i=c_i z^{-2}+O(z^{-2+j})$: in $D_i''+3D_i$ the other terms have order at least $\min(-2+j,1)$, and the indicial roots are $\pm2$. The outside forces are obtained by projecting $m_4(w-x_i)/r_{i4}^3$ onto the centered internal plane. Their common leading coefficient contributes only a multiple of $z^3 X$, and each noncommon correction has an extra factor $O(z^j)$. Thus the scalar outside forcing in the Gram equations starts strictly above $j$, a contradiction. The same bounds now give $D_i=c_i z^{-2}+O(1)$.

Set $W=w^2$ and $\mu=3m_4/(3+m_4)$. Write $E_i=W_0+(x_i^2)_0-2(D_i-c_i z^{-2})_0$, so $\sum E_i=3W_0+1$ by centering. Expanding
$$
 r_{i4}^{-1}=b_i z(1-\tfrac12 b_i^2 E_i z^2+o(z^2))
$$
shows the outside contribution to $U$ has coefficient $-m_4 b^3(3W_0+1)/2$ at order three. Also
$$
 \left[\sum_i\frac{W-D_i}{r_{i4}^3}\right]_3
 =b^3\left(3W_0-\tfrac34\sum E_i\right)=\tfrac34 b^3(W_0-1).
$$
Here $b_i^2 c_i=-1/2$. Since $w'=O(z^2)$ the center equation gives
$$
 9s^2\mu W_3=-\tfrac32 m_4 b^3(W_0-1).
$$
The inner potential plus $\lambda/2$ times the internal inertia is stationary in the three inner squares. Its variation starts at order at least four. Thus the coefficient of the total potential at order three is
$$
 0=-\tfrac12 m_4 b^3(3W_0+1)+\tfrac12\lambda\mu W_3 .
$$
This requires $7W_0+5=0$. But $I\ge(3+3m_4)^3/((3+m_4)U^2)>1$ by positivity and convexity on the real orbit. Since $I=1+\mu W_0$, this is impossible. This completes the equal-inner-mass exclusion.
