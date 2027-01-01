# A planar restricted motion with an exponential-polynomial amended potential

**Theorem proposed for review.** Place at least two distinct centers of positive masses at any fixed positions in a uniformly rotating plane, with nonzero angular speed. For a planar collision-free test trajectory, suppose the amended potential, evaluated along the motion on an open interval, is an exponential polynomial, a finite sum of terms $p_\nu(t)e^{\nu t}$ with complex exponents and polynomial coefficients. Then the particle is stationary in the rotating frame.

The constant case is [Zhou’s restricted theorem](https://arxiv.org/abs/2611.33570), which uses the zeros of complex distances on an algebraic curve. We use the same complex position coordinates and a related zero analysis. We keep the first and second derivatives of the measured potential as parameters, then test its nonconstant frequencies at a different boundary. No assumption of periodic motion, bounded coordinates outside the interval, or algebraic continuation in physical time is needed.

## Units and equations

Use units and an orientation so the rotation speed and the gravitational constant are one. The two independent complex coordinates are $z=x+iy$, $w=x-iy$. In real motion $w=\bar z$. Write $a_j,b_j=\bar a_j$ for the centers in those coordinates. All $a_j$ are distinct and all $b_j$ are distinct. Use $r_j^2=(z-a_j)(w-b_j)$ with positive lengths on the real arc. Denote the potential and the measured function by

$$
 \Omega(z,w)=zw/2+\sum_j m_j/r_j,\qquad F(t)=\Omega(z(t),w(t)).
$$

Use $D=d/dt$ and $p=Dz,\ q=Dw$. Direct differentiation, including the Coriolis force, gives

$$
 \begin{aligned}
 Dp&=-2ip+2\Omega_w,& 2\Omega_w&=z-\sum_j m_j(z-a_j)r_j^{-3},\\
 Dq&= 2iq+2\Omega_z,& 2\Omega_z&=w-\sum_j m_j(w-b_j)r_j^{-3}.
 \end{aligned} \tag{1}
$$

The Jacobi identity is $pq=2F+C$ for a constant $C$, since $D(pq)=2DF$. If $pq$ is identically zero, real motion is stationary. Otherwise regard the data as analytic or meromorphic germs on a subinterval where $pq\ne0$. In particular all the following identities hold in their function field.

## A finite determination lemma

At any fixed complex values $f,d,e,c$ with $c\ne0$, the following algebraic conditions admit only finitely many **position and length tuples** on the cover where $r_j\ne0$. The velocities are existentially quantified.

$$
 \begin{aligned}
 \Omega=f,\qquad pq=c,\qquad \Omega_z p+\Omega_w q=d,\\
 \Omega_{zz}p^2+2\Omega_{zw}pq+\Omega_{ww}q^2
            +4\Omega_z\Omega_w+2i(\Omega_w q-\Omega_z p)=e .
 \end{aligned} \tag{2}
$$

No finiteness assertion about a velocity fiber at a fixed position is needed. The argument holds over any algebraically closed extension of $\mathbb C$ as well. Apply it to $f=F,d=DF,e=D^2F,c=2F+C$.

Suppose a positive-dimensional image of positions existed. By taking a curve through the open set and normalizing, we would obtain meromorphic functions on a complete algebraic curve satisfying (2) generically with nonconstant positions. Indeed a nonconstant coordinate on a component can be included in a separating transcendence basis, then the other parameters specialized generically. Not every distance can be constant, since two fixed squared distances give the intersection of two circles with distinct real centers, finite also over the complex numbers. Choose a zero of one nonconstant distance on this complete curve. The velocities $p,q$ here are **variables in (2)**, not derivatives in the local parameter.

### Finite positions

At bounded $z,w$ there must be at least two zero lengths to cancel the potential pole. Hence at the point $z=a_j$, $w=b_k$ with $j\ne k$, and just $r_j,r_k$ vanish, to the same order $l>0$. In particular $z-a_j,w-b_k$ have order $2l$.

Both $\Omega_z,\Omega_w$ have order exactly $-3l$, with leading terms from $j,k$ respectively. The other singular contribution to each has order $-l$. All second partial derivatives have order at least $-5l$. Write $\operatorname{ord}p=s$, so $\operatorname{ord}q=-s$. In the first derivative condition a nonzero $s$ would give a unique term of strictly negative lowest order. Thus $s=0$. In the second derivative condition $4\Omega_z\Omega_w$ now has strictly lower order than every other term, impossible.

### A position coordinate has a pole

By interchanging $z,w$ if necessary (and reversing the sign of $i$ in the Coriolis term), let $z$ have pole order $l>0$. At the chosen zero we must have $w\to b_j$. All other lengths have poles. If $b_j=0$ then $zw$ tends to zero, so the single reciprocal pole cannot cancel. Otherwise $r_j$ has order $l$, $w-b_j$ has order $3l$ and $m_j/r_j\sim-zw/2$. Thus

$$
 \Omega_z\longrightarrow 3b_j/4,\quad
 \operatorname{ord}\Omega_w=-4l,\qquad
 \operatorname{ord}(\Omega_{zz},\Omega_{zw},\Omega_{ww})
          \ \ge\ (l,-3l,-7l)
$$

componentwise. These estimates follow by differentiating each reciprocal in one variable at a time. For instance its contribution to $\Omega_z$ is $-m_j/(2r_j(z-a_j))$, tending to $b_j/4$.

The first derivative condition and $pq=c$ force $\operatorname{ord}p=-2l$, $\operatorname{ord}q=2l$. The three Hessian terms in (2) have order at least $-3l$, and the Coriolis terms order at least $-2l$. Again $4\Omega_z\Omega_w$, of order $-4l$, cannot cancel. This completes the finite determination of positions.

In particular, if $F$ is constant, (2) already forces stationary motion. If $F$ is not constant, $z,w$ and the lengths are algebraic over the field generated by $F,DF,D^2F$. The arguments just given apply over its algebraic closure. A tuple transcendental over that field would give a positive-dimensional position image.

## An ordinary polynomial cannot describe escape

This real argument applies in three dimensions as well, using $F=|q|^2/2+U$ and the Jacobi integral with the vertical term. If $F$ agrees with a polynomial on a short interval, the identity extends over the full real solution. On every bounded time interval its finite upper bound excludes collisions, unbounded positions and unbounded rotating velocities by the Jacobi integral. Thus the solution exists on all of $\mathbb R$. A nonconstant polynomial positive everywhere has positive leading term of even degree $2k\ge2$.

For large positive time the particle must remain near one center or go to infinity. Indeed outside disjoint small balls about the centers and inside a large fixed ball, the observable is bounded. Continuity on the final half-line leaves just one region, and $F\to\infty$ forces convergence to the center or escape.

In the first case let $r$ be the distance to that center of mass $m$. The Jacobi identity gives $|q'|^2=2m/r+O(1)$ in rotating coordinates. The inertial relative velocity differs, up to rotation of the axes, by a term of size at most $r$. The inertial relative acceleration is the attraction to this center plus a bounded term. Consequently $(r^2)''=2m/r+O(1)\to+\infty$, impossible for a function tending to zero.

In the second case write $Q$ for the inertial position. Its norm is asymptotic to a positive multiple of $t^k$, and its acceleration is $O(t^{-2k})$. Its velocity therefore tends to a finite limit. This requires $k=1$ with a nonzero limit $v$ and $Q/t\to v$. With total mass $M>0$, bounded primary positions give
$
 Q''=-\frac{Mv}{|v|^3t^2}+o(t^{-2}),\qquad
 Q=vt+\frac{Mv}{|v|^3}\log t+o(\log t)
$
by two integrations. Thus $F-|v|^2t^2/2$ has leading term $(M/|v|)t\log t$, incompatible with a quadratic polynomial. This proves the assertion.

## The torus of exponents

Suppose now that some nonzero exponent occurs. Take a basis $\alpha_1,\ldots,\alpha_s$ for the free abelian group generated by the exponents and put $Z_j=\exp(\alpha_j t)$. They are algebraically independent over $\mathbb C(t)$. Indeed in any polynomial relation collect distinct exponentials after clearing denominators. Applying sufficiently high powers of $D-\nu$ for all but one of the exponents kills all but one term, and acts invertibly on the surviving polynomial factor. Thus $F$ is a Laurent polynomial in the $Z_j$. By the finite determination lemma we may work in a finite extension of $\mathbb C(t,Z_1,\ldots,Z_s)$ containing the positions and all the lengths. Differentiation extends uniquely since the characteristic is zero. In particular it gives (1) on that extension.

Choose an integral primitive linear functional on the exponent lattice taking distinct values on the finitely many occurring exponents and taking a negative minimum. Choose the sign so some occurring nonzero exponent has negative value. Use a unimodular change of lattice coordinates to make this functional the first coordinate. We obtain a variable $u$ and remaining variables $Y$, all monomials with nonzero exponential rates. Embed the finite extension into Puiseux series in $u$ over the algebraic closure of $\mathbb C(t,Y)$. This is the characteristic-zero Newton–Puiseux theorem over an algebraically closed coefficient field.

If $Du=\alpha u$, differentiation on these series is coefficientwise with
$D(Au^b)=(DA+\alpha b A)u^b$ for rational $b$. It is a derivation extending the original one and so agrees on algebraic elements. In particular differentiation **never decreases order**. A leading homogeneous term means its coefficient times its power of $u$. Differentiation on such terms uses this same rule, even when the result is zero. The leading homogeneous term of $F$ has negative order and is a single exponential monomial times a nonzero polynomial in $t$. Call it $F_0$. Since the exponent is nonzero, $D^3 F_0\ne0$.

## Testing the leading order

If both $z,w$ are bounded, neither component of the acceleration can have a pole. A length zero at $z=a_j,w=b_j$ would be unique. If the orders of the two coordinate differences are $a,b$, the length has order $(a+b)/2>0$. The force is unbounded in at least one component since $a,b$ cannot both be at least $3(a+b)/2$. If just one length vanishes away from its center, the nonzero coordinate difference in a force numerator suffices. With two zero lengths at $z=a_j,w=b_k$, $j\ne k$, choose one with the larger vanishing order. Its nonzero numerator gives a pole of order three times that order. The other contribution in this component has pole order only the other length's order. Thus bounded positions force all reciprocal lengths to be bounded, contrary to the pole of $F$.

We may therefore take $z$ to have pole order $l>0$. No length can tend to zero, since only one could, and division of the first equation of (1) by $z$ would give an unbounded right side with bounded left side. It follows that $zw$ has a pole with leading term $2F_0$.

In fact every length has a pole. Otherwise a bounded length must be a unit, say $r_j$, and $w$ tends to $b_j\ne0$ by the pole of $zw$. The equation

$$
           (D-i)^2 w=-\sum_j m_j(w-b_j)r_j^{-3}
$$

then has nonzero constant term $-b_j$ on the left and zero on the right, impossible. This includes a nonzero leading coefficient in the Puiseux field, since the limit $b_j$ would be a complex constant.

Let $Z,W$ denote the leading homogeneous terms of $z,w$. The scaled right side of the equation for $z$ is now of strictly higher order than $z$. The same is true for $w$. To check the latter when $w$ tends to zero with order $0<b<l$, every term with $b_j\ne0$ has order $3l/2>b$ and a term with $b_j=0$ is $w$ times a positive-order reciprocal cube. For $w$ unbounded or of order zero the comparison is immediate. Therefore

$$
             (D+i)^2 Z=0,\qquad (D-i)^2 W=0,\qquad ZW=2F_0.
$$

The product rule gives $D^3(ZW)=0$. Equivalently, the two operators on the factors add to the ordinary derivative on the product, and each factor is killed after two applications. But $D^3 F_0\ne0$. This contradiction proves the theorem.

## Scope

In space there is a third coordinate and the two-variable factorization of a squared distance no longer applies. Several centers can simultaneously be at complex zero distance from one point. A varying Cartesian trajectory can also have the same scalar speed data even if two distances are fixed. The [spatial two-center proof](two-centers.md) replaces the finite determination argument in the case of a circular binary.
