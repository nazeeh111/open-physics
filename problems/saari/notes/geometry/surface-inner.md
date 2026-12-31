# Three equal inner units on a surface at natural time scale

**Proposed additional restriction.** On a spatial four-body distance surface, let the three edges from one outer body to an equal-mass inner triple be exactly the three maximal poles at a generic point of an infinity divisor. Suppose the three inner lengths are units there. This is impossible if the physical time derivation preserves the valuation ring and maximal ideal, induces a nonzero residue derivation, and in the bounded normalized nondegenerate plane frame has bounded skew rate. These are the natural-scale hypotheses, equivalent here to taking $h=1$ in the moving-frame normalization with nonzero residue action. The final section treats faster scales separately. The argument does not exclude an inner zero or an additional weak pole.

The local field includes the scalar products of position and velocity. All statements about order at a divisor allow passage to a finite extension. We use the same notation and scaling as [the maximal-star curve argument](star-reduction.md), normalizing the three inner masses to one.

## A three-body lemma without positivity of the limiting shape

Let a one-variable complex function field with a nonzero derivation carry the Gram data of a centered Newtonian triple of unit masses, with signed nonzero lengths and constant potential $U\ne0$. By Gram data we mean all the products of two relative position vectors and their velocities, satisfying the product-rule equations of Newtonian motion, with the block Gram matrix of rank at most three. Then all three lengths are constant.

The internal inertia $I_T$ has constant second derivative since kinetic energy is constant. This follows from the Gram equations and constant potential. If inertia varies, the field contains a time element $t$ with derivative one such that $I_T$ is a polynomial in $t$ of degree one or two. Indeed if $I_T''\ne0$ take $t=I_T'/I_T''$, and otherwise take $t=I_T/I_T'$. The field is a finite extension of $\mathbb C(t)$. We will exclude a pole over $t=\infty$ in this case. If inertia is constant, possibly zero, take any pole of a varying length on the normalized complete curve.

There cannot be three poles, since $U\ne0$. For variable inertia and a single divergent length, the other two lengths are both units or both vanish, with the same order of vanishing in the latter case. In mass-orthonormal coordinates, write the two-by-two Gram blocks as $G=X^T X, B=X^T X', N=(X')^T X'$ and the symmetric force matrix as $A$, with $X''=-XA$. They satisfy
$$
 G'=B+B^T,\qquad B'=N-GA,\qquad N'=-A B-B^T A .
$$
Write $G\sim t^m G_0$, $A\sim t^p A_0$ for the leading matrices. The two nondominant edge directions have zero squares and nonzero pairing under $G_0$, so it is invertible. Here $m>0, p\ge0$, and $A_0$ is an invertible nonscalar matrix, being a sum of two nonzero multiples of the two independent, nonorthogonal edge forms. Differentiation reduces every nonconstant leading power of $t$ by one. Thus $N\sim t^{m+p}G_0A_0$ by the second derivative of $G$. The symmetric part of $B$ is $O(t^{m-1})$ as $t$ tends to infinity. Its skew part must have the same bound by the equation for $N'$, because a nonzero skew two-by-two matrix cannot commute with a nonscalar symmetric matrix. Dividing the position and velocity blocks by $t^{m/2}$ and $t^{(m+p)/2}$, respectively, gives a limiting block diagonal Gram matrix of rank four, impossible. For constant inertia a single pole is already impossible by the weighted sum of the squares.

It remains to consider two poles. Write $u=q_2-q_1$ for the unit pair and $w=q_3-(q_1+q_2)/2$. Let
$$
 P=u^2=r^2,\quad W=w^2,\quad H=u\cdot w,\quad
 r_\pm^2=W+P/4\pm H,\quad
 B=r_+^{-3}+r_-^{-3},\quad C=(r_+^{-3}-r_-^{-3})/2 .
$$
Thus $I_T=P/2+2W/3$, $U=1/r+1/r_++1/r_-$, and
$$
 u''=-\lambda u-2C w,\quad
 w''=-3B w/2-3C u/2,\quad
 \lambda=2/r^3+B/2\to\lambda_0=2U^3\ne0.
 \tag{1}
$$
Use $G=u\cdot w', J=u'\cdot w, F=u'\cdot w', L=(w')^2$. The equations for $(H,G,J,F)$ have limiting homogeneous operator given by the tensor product rule for a harmonic oscillator of nonzero frequency square $\lambda_0$ and a free particle. It is invertible. Explicitly the limiting right sides are $(G+J,F,F-\lambda_0 H,-\lambda_0 G)$. The other terms are read from (1); for instance
$$
 G'=F-3BH/2-3CP/2,\quad
 F'=-\lambda G-3BJ/2-CW'-3CP'/4 .
$$

### Variable inertia

Take $t\to\infty$ and let $m=1$ or 2 be the degree of $I_T$, so $W\sim W_* t^m$. Let $D$ be the maximum of $m$ and the pole exponent of $H$ and $e>0$ the smaller pole exponent of $r_\pm$. Then $B,C=O(t^{-3e})$. All four mixed products are $O(t^{D-3e})$ by the preceding invertible operator, since differentiation lowers degree and the inhomogeneous terms use $P,P',W,W'$ times $C$. Hence $H=o(t^D)$, so $D=m$, $e=m/2$, and all four are $O(t^{-m/2})$.

If the two distant signed lengths have leading ratio one, then $B\sim B_* t^{-3m/2}\ne0$ at leading order and $C=o(t^{-3m/2})$. From (1),
$$
 L'=-3BW'/2-3CG,\qquad W''=2L-3BW-3CH.
 \tag{2}
$$
Thus $L=L_0+3BW+o(t^{-m/2})$, and $W''=2L_0+3BW+o(t^{-m/2})$. This is impossible since $W$ is a polynomial plus a constant and $O(t^{-m/2})$, by the potential.

If the leading ratio is minus one, we have
$$
 C\sim C_* t^{-3m/2},\quad C_*\ne0,\qquad
 H\sim-2CW/\lambda_0,\qquad G\sim-CW'/\lambda_0 .
$$
Indeed $G'$ gives $F=O(t^{-m/2-1})$ since $m\ge1$. Now $J'=F-\lambda H-2CW$ gives the formula for $H$, and $F'$ gives that for $G$. Expansion of the opposite signed branches gives $B\sim-3CH/W$, $1/r_++1/r_-=O(t^{-2m})$. Thus (2) gives
$$
 L'\sim3CH W'/W,\qquad
 L=L_0-3CH/2+o(t^{-2m}),\qquad
 W''=2L_0+3CH+o(t^{-2m}).
$$
This contradicts the polynomial-plus-constant expansion for $W$, now with error $O(t^{-2m})$.

### Constant inertia

Now $W$ is bounded, so $H$ has a pole. Take $z=1/r_+$ of order one. Then $H\sim H_* z^{-2}$, $r_-/r_+\to\pm i$, $B,C=O(z^3)$. Put $\eta=\operatorname{ord}(z'/z)$. If $\eta<0$ a largest pole among all Gram entries would differentiate to a strictly larger pole, impossible because their equations have bounded coefficients. If $\eta>0$ the invertible mixed operator above precludes the pole of $H$. Thus $z'/z\to\sigma\ne0$.

All mixed products are $O(z^{-2})$. Indeed $F=G'+O(z)$, $H'=G+J$ and $H''=2F-\lambda H+O(z)$ give this successively for $F,G,J$. Using the equation for $F'$ gives
$$
 (4\sigma^2+\lambda_0)G_{-2}=0,\quad
 (4\sigma^2+\lambda_0) H_*=-4\sigma G_{-2}.
$$
Thus $G_{-2}=0$, $\lambda_0=-4\sigma^2$ and $J\sim-2\sigma H$. Let $S=(1/r_++1/r_-)_1\ne0$, and let $R=-Bu/2-2Cw$ be the exterior force on the binary. Then $(u\cdot R)_1=-S$, $(u'\cdot R)_1=2\sigma S$. The radial identity
$$
             P'''+(2/r^3)P'=2(u\cdot R)'+4u'\cdot R
$$
gives $P_1=-2S/\sigma^2$. The potential instead requires $P_1=4S/\lambda_0=-S/\sigma^2$. This finishes the three-body lemma.

## Application to the boundary field

Use $z$ as an initial reciprocal maximal length and hold it fixed while expanding an arc in the physical time increment $\tau$. The residue derivation gives a nonconstant motion of the projective leading ratios. All estimates here are coefficientwise in $\tau$. Position vectors and velocities after multiplication by $z$ are bounded in an inertial frame chosen at the initial point. The leading inner position vectors $z x_i$ for the centered triangle are collinear along a null line, pairing nontrivially with the leading null vector $zw$. The physical inner lengths are units by assumption. The inner products of positions and velocities of the inner subsystem are bounded, by the same projection estimate as the first section of [equal-star.md](equal-star.md) with $e=t=0$. In particular this does not require an invertible internal Gram in the limit.

The three physical inner lengths and the Gram data of the internal positions and velocities descend to the residue field, of transcendence degree one, with its nonzero derivation. The exterior terms in their equations have order at least one, since the physical outer forces have order at least two and the positions and velocities at least minus one. Thus they satisfy the three-body lemma with potential $U>0$, including the rank condition by vanishing of the four-by-four determinant. All three limiting lengths are constant.

In an orthonormal basis of the inner labels write the physical product matrices as $G=X^TX, B=X^TX', N=(X')^TX'$. Their limits are constant as well. Indeed $G$ and the force matrix $A$ are constant. Thus $B$ is skew and $N=(GA+AG)/2$ is constant. The equation for $N'$ gives commutation of $B$ with $A$. If $A$ is nonscalar this gives $B=0$; if scalar, $B'=N-GA=0$.

## The first exterior term cannot be continued through a chosen zero

In the leading **scaled** motion both null lines stay fixed in the inertial frame. The outer vector is affine and null, hence proportional to one fixed null vector. For the inner triple each leading vector and its acceleration lie on the same null line. Differentiating its zero square twice makes its derivative null and orthogonal to the vector, hence proportional to it in three dimensions. We can therefore write
$$
 (zx_i)_0=p_i(\tau)e_-,\qquad
 (zw)_0=q(\tau)e_+,\qquad e_-\cdot e_+=1 .
$$
Here $q$ is affine, $p=(p_1,p_2,p_3)$ is centered, and $p''=-A p$, extending the constant symmetric force matrix by zero on the constant labels. Each $p_i$ is entire and solves the fourth-order equation from the degree-two characteristic polynomial of the internal force. All are nonzero at the initial point. The leading outer squared lengths are $-2p_i q$. In particular the ratio $p_1/p_2$ is nonconstant since the projective ratios vary and $\sum p_i=0$.

There is a finite point $\tau_*$ with $q(\tau_*)\ne0$ at which one of the $p_i$ vanishes to strictly greater order than both others. Indeed, if the ratio is transcendental meromorphic on the plane, at least one of $0,-1,\infty$ is attained infinitely often by the great Picard theorem at infinity. A rational nonconstant ratio attains at least two of them at finite points. A nonzero affine $q$ can remove at most one point. The centered relation then gives the strict inequality of orders, even after common zeros. Write $y=\tau-\tau_*$, take the distinguished index $i$, and let $p_i\sim a y^n$. We have $1\le n\le3$.

For clarity about the coefficient comparison, take a common Puiseux lattice in the initial parameter $z$ at a generic smooth point of the divisor. Choosing a local coordinate along it, the bounded logarithmic vector field gives ordinary Taylor germs in $\tau$ for every coefficient. Equivalently one may first take the initial Laurent expansions in a transverse uniformizer, then integrate the scaled Newton equations coefficient by coefficient. At all orders strictly between zero and one the equations for $G,B,N$ have constant linearization at their constant limiting values and no exterior forcing. Their coefficients are entire in $\tau$ by induction, since products of earlier coefficients are entire. At order one, lower-order nonlinear terms are still entire. The new forcing comes from the products of $(zx_i)_0,(zx_i')_0$ with the exterior acceleration coefficient. It is convenient to describe it using the matrix of the displayed scaled null vectors $X_*$, and
$$
 F_{*,i}=m_4(q e_+-p_i e_-)\,(-2p_i q)^{-3/2}
$$
projected onto centered labels. The powers use the continued signed roots. The two inhomogeneous terms in $B', N'$ are respectively $X_*^T F_*$, $(X_*')^T F_*+F_*^T X_*'$, using the same matrix convention as $X$. There is no such term in $G'$.

Continue these linear equations along a path to a punctured neighborhood of $\tau_*$, avoiding all earlier zeros. To isolate the singular part, first ignore the force variation $\Delta A$ linear in $G_1$. A particular solution for the three product variations is obtained by polarizing $X_*$ with a solution $Y''=-Y A+F_*$, so the position Gram correction is $X_*^T Y+Y^T X_*$. This follows by differentiating the polarized expressions since $X_*''=-X_* A$. The omitted terms contribute to the Gram at least two orders later than the singularity of $G_1$: they enter only $B',N'$, while the first derivative $G'$ is a sum of mixed entries. More explicitly, the impulse kernel from the forcing in these equations to the position Gram has a zero of at least order one at the time origin. Its expansion can be integrated termwise against local Puiseux powers, allowing logarithms. Since the largest pole exponent of the forcing is $3n/2$, the resulting $G_1$ is bounded up to terms of order $2-3n/2$ and logarithms. The correction from the omitted terms is bounded up to order $4-3n/2$ and logarithms, strictly above $-n/2$ for $n\le3$. This also follows by applying the constant-coefficient variation-of-constants formula first to the full linear system and then to the system with $\Delta A$ removed.

The inner potential variation is $-\operatorname{tr}(A G_1)/2$ up to entire terms. For the polarized particular solution this is $\sum_i p_i'',e_-\cdot Y_i$. The centering projection can be omitted inside this sum since $\sum p_i''=0$. For $n=1$ this variation has no pole. For $n=2,3$, only the distinguished index can contribute at order $-n/2$. The other indices have at most simple zeros if the distinguished index has order three, since a common zero of order two in all three would make the solution of $p''=-A p$ identically zero. Their corrections therefore stay bounded. At the distinguished index, write $l^2=-2a q(\tau_*)$ with the continued sign. Twice integrating the leading term of $e_-\cdot F_{*,i}$ gives coefficient
$$
         \frac{m_4 q(\tau_*)/l^3}{(1-3n/2)(2-3n/2)}
 \quad\text{at power }2-3n/2.
$$
Contributions to $Y$ from its constant force matrix are two orders higher, which is sufficient even at $n=3$. Multiplying by $p_i''$, the ratio of the inner potential coefficient at order $-n/2$ to the exterior one $m_4/l$ is
$$
      -\frac{n(n-1)}{2(1-3n/2)(2-3n/2)} .
$$
For $n=2,3$ this is $-1/2,-12/35$ respectively. Neither cancels the exterior term. At $n=1$ the exterior pole is unopposed. This contradiction proves the stated natural-scale exclusion.

## Faster clocks when the inner lengths remain units

In this case the argument is shorter. Use $h=z^\gamma\to0$ with the scaling of [the two-zero calculation](two-zeros.md), where the time increment is $h\tau$. The two independent residue and transverse variables are a varying projective length ratio and a reciprocal maximal length. The three inner lengths are units. As before the inner Gram data, now formed with velocities multiplied by $h$, are bounded by projection onto the nondegenerate leading plane. The scaled position vectors have zero leading acceleration since the inner force operator is bounded. Thus the null vectors have the form
$$
 (zx_i)_0=p_i(\tau)e_-,\qquad (zw)_0=q(\tau)e_+
$$
for affine functions $p_i,q$, where $\sum p_i=0$, all initial values are nonzero and the two null vectors pair to one. Affine null lines are scalar multiples of fixed null vectors since their constant and linear terms are orthogonal and null.

The ratio $p_1/p_2$ must be nonconstant. If not, all normalized projective length ratios are constant in the leading motion. The residue derivation is then zero, since the residue field is a finite extension of the projective ratio field. As with an ordinary curve, the leading acceleration on the plane is now
$$
              (S-\sigma)(S-(1+\gamma)\sigma)
$$
for skew $S$ and $\sigma=(h z'/z)_0$. It vanishes on a nondegenerate plane, so $S=\sigma=0$ by the elementary skew-matrix observation of the [two-exceptional-edge argument](curve-two.md). This contradicts the minimal scaling defining $\gamma>0$. In particular the three nonzero affine functions $p_i$ have distinct projective zeros. At least two of these zeros are finite.

With the physical inner lengths still unscaled, the three leading inner squares are polynomials of degree at most two. Indeed the leading Gram equations are $G'=B+B^T, B'=N,N'=0$ in the scaled time. Their reciprocal square roots sum to a nonzero constant. At least one square is constant, by continuation to infinity. If some varies, exactly two vary, and their signed reciprocals cancel identically. Because the masses are equal these two polynomials coincide, say with common value $P(\tau)$.

At every coefficient through order one in the initial scale $z$, the inner product equations for $G,B,N$ are obtained by integrating a constant linear triangular system, with forcing from strictly earlier coefficients and from functions of the leading inner squares. Indeed each internal acceleration is multiplied by $z^{2\gamma}$, and the physical outer product contributions first enter at order $1+2\gamma>1$. Thus these coefficients, and those of the inner potential, continue along any path avoiding the zeros of $P$. If all leading squares are constant, they are entire. Constancy of the potential requires the same continuation for
$$
                  \sum_i (-2p_i q)^{-1/2}.
$$
Every finite zero of a $p_i$ is a genuine singularity. If $q$ does not vanish there, only one term is singular. If $q$ vanishes there, one term has a simple pole and the other two have at worst order $-1/2$. Therefore $P$ must have two distinct finite roots, precisely the two finite zeros of the $p_i$, and one of the $p_i$ is constant.

But then the earlier inner coefficients near infinity expand in **integer** powers of $1/\tau$ with possible finite powers of logarithms. This follows from the quadratic degree of $P$, and closure of convergent Laurent expansions with finite log degree under summation, products, differentiation and termwise integration on a sector. For the displayed exterior sum, if $q$ is nonconstant, the single constant $p_i$ contributes a nonzero half-integer term at infinity, whereas the other two give integer powers. If $q$ is constant, the two varying $p_i$ contribute half-integer series whose sum cannot vanish identically because their roots are different. Neither behavior can be matched by an integer Laurent series with logarithms. Equivalently some power of the monodromy around infinity minus the identity annihilates such integer-log series, but does not annihilate the nonzero half-integer part. This rules out the faster clocks.

Finally, a natural clock with zero induced residue derivation at the chosen scale is already excluded by the unit computations of [the equal-inner triple note](equal-star.md). Those comparisons use only leading coefficients, differentiation of a term of nonzero order by its logarithmic rate, and the fact that the derivative of a unit has positive order. When the residue derivation is zero, these same rules hold over the residue field. More directly, if $z'/z$ has order zero and a unit derivative has positive order, the divisor is transverse to the saturated foliation, already excluded in [the surface note](equal-surface.md). If $z'/z$ has positive order as well, the leading acceleration is $S^2$, which kills the exterior null line and preserves the other. The two lines pair nontrivially, so both are killed, forcing $S=0$ and a singular limiting inner force. The projection argument under “The remaining three inner units” in [the maximal-star curve calculation](star-reduction.md) then forces the nonzero-mode limiting velocity square to vanish, contrary to the limiting potential $U\ne0$. This last use of the transverse argument concerns four equal masses; for three equal inner masses and arbitrary outside mass, the same transverse local star exclusion follows from [equal-star.md](equal-star.md).

Thus the three physical inner **units** are excluded at a star of three maximal lengths for equal inner masses. Cases with an inner zero or an additional weaker pole are not concluded from this comparison.
