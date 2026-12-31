# A triangle of homogeneous zeros on a distance surface

**Proposition.** Suppose a collision-free Newtonian spatial four-body solution with positive masses and constant centered inertia has a signed distance closure of dimension two. On any component at infinity on which exactly $12,13,23$ have zero homogeneous length, all three **physical** lengths are bounded at the generic point of every divisor above that component on the normalization. No condition on mass ratios is needed here.

The two kinds of lengths must be distinguished. A zero homogeneous length only says that the edge grows more slowly than a maximal edge. The purpose of this proof is to exclude all such slower poles. All algebraic limits and all dot products in this argument are complex, the latter bilinear.

## Two normalizations at the same time

Assume a slower pole exists. Use the finite reduced phase extension from [the two-zero proof](two-zeros.md) and a divisor over the specified component. The same bounded-frame construction applies in ordinary rank two by [the frame argument](curve-two.md). Extend valuations to the finite field as necessary. Normalize orders so that the fastest divergent length within 123 has order $-1$, and let $z$ have order one. We may take $z$ to be the reciprocal of that inner length. The three exterior lengths have common order $-b$, $b>1$. The leading squares of these exterior edges, considered projectively, range over the entire line
$$
                  \sum_{i=1}^3 m_i s_i=0 .
$$
Indeed the image of the infinity component has dimension one since squaring is finite. In particular the three $s_i$ at the generic point are nonzero and pairwise distinct. One ratio $y$ of their lifts is a transcendence basis of the residue field over the complex numbers. Here a lift means the actual ratio of the squared exterior lengths.

Let $Q$ be the center of 123. Work with the following **three scaled vectors in a single orthogonal frame** at the initial time
$$
 u=z(q_2-q_1),\qquad v=z(q_3-q_1),\qquad
 w=z^{2b-1}(q_4-Q).
$$
Every product of these vectors is bounded. In fact $u^2,v^2,(u-v)^2$ are bounded by scale choice. Inertia gives $w^2=O(z^{4b-4})$ by separating the inertia of 123 from that of the two centers. If $x_i=z(q_i-Q)$, the exterior squares are
$$
      z^{2b}r_{i4}^2=z^{2-2b}w^2-2 w\cdot x_i+z^{2b-2} x_i^2.     \tag{1}
$$
In particular $2w_*\cdot u_*=s_1-s_2\ne0$, where a star denotes the initial residue. We label an edge of bounded physical length by 12, which is possible since the potential is nonzero. Then $u_*,w_*$ are nonorthogonal null vectors. Their plane is nondegenerate. Realize that plane in a bounded orthogonal chart and recover $v$ by its two pairings and the square root of its remaining normal square. This is where different powers on $w$ and $u,v$ matter. Merely scaling all positions by $z^b$ loses the inner Gram data.

Choose $h=z^\gamma$ as in [the valuation argument](two-zeros.md), now with just $y$ in the residue transcendence basis. More explicitly, let $\partial$ be the physical derivation, $\Omega$ the skew matrix of the moving frame and
$$
 \gamma=\max(0,-\nu(\partial z/z),-\nu(\partial y),-\nu(\Omega)).
$$
Here $\nu$ is order and for matrices takes the least entry order. The skew matrix is obtained from the velocities of two frame vectors with nondegenerate Gram block. The inertial derivative in the frame is $\partial+\Omega$. The operator $h\partial$ preserves orders on scalars in the sense of never decreasing them, and $h(\partial+\Omega)$ does so on vectors. These assertions follow by the coefficient-field argument in the linked proof. They apply to rational powers after finite base change. For inertial Taylor series hold the initial scale factors $z,z^{2b-1},h$ fixed, with $t=h\tau$. By the product rule the scaled vectors and all their $\tau$ derivatives are bounded. Equation (1) continues to hold with those frozen factors, including the stated stronger bound on $w^2$. From now on primes are in $\tau$ and zero subscripts denote reductions as time series. In particular
$$
 u_0'' ,v_0''\ \text{receive no exterior force},\qquad
 w''=O(h^2 z^{3b}).
$$
The exterior accelerations in $u'',v''$ cost at least $h^2 z^{b+2}$ since the corresponding unscaled differences are $z^{1-2b}w-z^{-1}x_i$ and the inverse cubes cost $z^{3b}$. The first statement refers only to these terms, not the inner forces.

## A consequence of fast affine motion

Whenever $\gamma>0$ and $u_0,v_0,w_0$ are affine in $\tau$, the three leading squares in (1) **cannot stay proportional to their initial values**. Suppose otherwise. Then $h\partial$ acts by zero on the residue field since it annihilates the residue of $y$. Put $\sigma=(h\partial z/z)_0$ at the initial point. For any scalar of order $j$, successive derivatives with the time factor frozen have leading multipliers
$$
     j\sigma,\quad j(j-\gamma)\sigma^2,\quad
      j(j-\gamma)(j-2\gamma)\sigma^3,\quad\ldots .
$$
This follows by applying $h\partial$ to a power of $z$ times a unit and accounting for each previously frozen $h$. For $j=-2b$ none of the displayed factors apart from $\sigma$ can vanish. The leading exterior squares from (1) have degree at most two. Thus $\sigma=0$. Every leading Gram entry of $u,v,w$ is then constant by the same differentiation rule.

For affine vectors with fixed Gram matrix the velocities are mutually orthogonal and null by the quadratic coefficients. If nonzero they are multiples of one null vector $d$. The linear coefficients make $d$ perpendicular to all the initial vectors. Indeed the symmetric part of a rank-one matrix formed from the velocity multipliers and the list of pairings with $d$ is zero, so one list is zero. The plane of $u_*,w_*$ has a nondegenerate normal line, excluding such $d$. Thus all three leading velocities vanish. Since the scaled derivation kills residues and $\sigma=0$, their vanishing forces the skew residue of $h\Omega$ to kill the same plane, hence to vanish. This contradicts the choice of $\gamma>0$.

## Just one fastest inner edge

Relabel to make 23 the unique inner edge of order $-1$. Use $r=r_{12},s=r_{13}$ and now $u_*,v_*$ are null with $c=u_*\cdot v_*\ne0$. The [two-zero proof](two-zeros.md), equations (1)–(5) there, applies with the following replacements
$$
 \begin{split}
 A_0/r+B_0/s&=U-zF,\qquad A_0=m_1m_2,\quad B_0=m_1m_3,\\
 F&=\frac{m_2m_3}{z r_{23}}+
        z^{b-1}\sum_{i=1}^3\frac{m_i m_4}{z^b r_{i4}},\qquad
 F_0=\frac{m_2m_3}{\sqrt{-2C_0}},\qquad C=u\cdot v .
 \end{split}                                                     \tag{2}
$$
Here and below square roots have the indicated signed branch. The omitted forces inside the parentheses in the two vector equations have order at least three from 23 and $b+2>3$ from body 4. Their scalar remainders and all derivatives retain those orders. This is enough for all finite-order comparisons below. For example the extra negative exponent in $z^{2-2b}w^2$ in (1) causes no loss since the exterior lengths, scaled by $z^b$, and their reciprocals have bounded derivatives at every order.

When the leading vectors are affine write $u_0=A u_*,v_0=Bv_*$ for affine $A,B$ equal to one initially. This follows because a line through a nonzero null point on the three-dimensional null cone is radial. Thus $C_0=cAB$ and $K_0=c(A'B-AB')$ for $K=u'\cdot v-u\cdot v'$. If $C_0$ is constant, $A=B=1$ and the leading exterior squares are proportional by (1), since $w_0$ is also a radial affine line. This is impossible in the fast case. In that fast case it is also impossible if $F_0$ is entire, since the reciprocal square root of a nonconstant polynomial has a finite singularity.

Here is the detailed use of the three alternatives of that proof.

1. **Both $r,s$ are units.** For $h=1$ the polynomiality of $C_0$ of degree at most two still holds. To see it independently, the scaled inner inertia $J=\sum_{i=1}^3 m_i x_i^2$ has $J_0=-2m_2m_3 C_0/(m_1+m_2+m_3)$. Its third derivative from the inner forces is $2h^2 z^2(U-z^b\sum_i m_i m_4/(z^b r_{i4}))'$ by the pair virial calculation. The remaining terms are $O(h^2 z^{b+2})$. Thus $J_0'''=0$. The two scalar identities at $h=1$ then give $(fg C^4)'=0$, $K=(C/2)(f'/f-g'/g)$ on reductions, $f=r^{-3},g=s^{-3}$. If $C$ varies, at infinity one inverse cube tends to a nonzero constant and the other to zero. The equation for $K'$ contradicts its order there, exactly as in that proof. For constant $C$ the two derivatives $u_0',v_0'$ in a single nondegenerate normal line would require $(m_1+m_2)(m_1+m_3)=m_2m_3$. For $h\to0$ the vectors are affine. With $D=z^2/h^2$, the $D\to0$ and $D=1$ arguments of that proof already give constant $C_0$. The algebraicity used at $D=1$ holds because the residue of the unit is algebraic over the one exterior ratio, with the latter rational in $\tau$ by (1). When $D\to\infty$ the two leading squares are quadratic or lower and constant by the potential. Through order one the equations for their third derivatives have the positive factor $1/D$ and no direct spectator terms. Their coefficients are polynomial by integration, forcing $F_0$ polynomial by (2).
2. **Just $r$ is a unit.** Write $s=z^{-\delta}l$ with $0<\delta<1$. At $h=1$ the harmonic and affine terms in the leading $v$ give $c=0$ by its null square as in the linked proof. At $h\to0$ the leading vectors are affine. In equation (4) there put $D=z^{2-2\delta}/h^2$. If $D\to0$ or $D=1$, its leading equations already give constant $C_0$, including the exceptional double root of $l_0^2$. When $D\to\infty$, $l_0^2$ and $(r^2-r_*^2)/z^\delta$ at order zero are both polynomials of degree at most two, hence constant by their inverse square-root relation. Here $r_*=A_0/U$. Through order $1-\delta$ their coefficients are polynomial by the positive factor $1/D$ in (4) and the fact that the spectator forces start at order $3(1-\delta)$ or higher, while the other omitted self term has order at least $2+\delta>1-\delta$. The potential formula for $(r^2-r_*^2)/z^\delta$ at that order forces $F_0$ polynomial.
3. **Both vanish.** Use $\ell=z^p$, $p>0$, for their common scale. Put $\rho=m_3/m_2,\ \kappa=m_2/\rho^2,\ P=r^2/\ell^2,\ Q=s^2/(\rho^2\ell^2),\ H=h^2/\ell^3,\ D=(z\ell)^2/H,\ E=\ell D$. Bounded accelerations and $c\ne0$ force bounded $H$. Equation (5) of the linked proof excludes $H=1$ by its two incompatible conditions on $K_0$. Thus $H\to0$ and the leading vectors are affine. For $E\to0$ it gives $P_0=P_0(0)(AB)^{4/3}$. If $D\to0$, $K_0=0$ gives $A=B$ and hence proportional exterior squares, already impossible. For $D=1$ or $D\to\infty$ the third derivative of $P_0$ is rational and so $AB$ must be constant by the cubic radical. For $E\to\infty$ or $E=1$ the linked polynomial comparison gives constant $P_0$ or, only when $E=1$, a nonconstant linear $P_0$ proportional to $C_0$. In the constant case $F_0$ is entire. Indeed through order one $P$ and the positions have polynomial coefficients by the positive factors $D^{-1}$ and $H$. In the first identity of (5) divided by $E$, the first direct spectator correction on the right is above order one. The order-one term of $Z=(Q-P)/\ell$ on the left contains a nonzero multiple of $F_0$ plus a polynomial. This proves the claim by integration. The linear case requires the following residue check.

### The exceptional linear square

For this paragraph take $\ell=r(0)$, $h=z\ell^3$ so $P(0)=E=1$ exactly. This changes fast time only by a unit. Write $a=\ell_p\ne0$, $q=P_0$, $s_1=q'\ne0$, $C_0=cq$, $K_0=k s_1$ with $k=\pm c$. Through order $p$ the scaled position coefficients are affine since $H=z^2\ell^3$. The coefficients of $P,Q$ below order $p$ are polynomials of degree at most two since $D^{-1}=\ell$. At order $p$ their nonpolynomial terms obtained by three integrations are
$$
 [P_p]_{1/2}=-\frac{16a\kappa}{3s_1^2}(\tfrac12 c+k)q^{3/2},\qquad
 [Q_p]_{1/2}= \frac{16a\kappa}{3s_1^2}(\tfrac12 c-k)q^{3/2}.
$$
For example the nonpolynomial right side in $P_p'''$ is $2a\kappa s_1(c/2+k)q^{-3/2}$. Put $f=P^{-3/2},g=Q^{-3/2}$ using $\sqrt Q=-s/(\rho\ell)$. The integer-power parts of $(f+g)_p,(g-f)_p$ are $16a\kappa k/(s_1^2q),-8a\kappa c/(s_1^2q)$ respectively. All other contributions on the right of
$$
 -Z'''=2\kappa[(g+f)'C+2(g+f)C'+(g-f)K]+O((z\ell)^2)
$$
at order $p$ have half-integer powers. The displayed terms give a nonzero coefficient $16a\kappa^2kc/s_1$ on $q^{-1}$. On the other hand $Z=P(2W\sqrt P-\ell W^2P)/(1-\ell W\sqrt P)^2$, $W=(U-zF)/A_0$, has algebraic coefficient at $p$. For this assertion even the lower spectator coefficients are algebraic, by the affine position coefficients through order $p$ and the formulas for the squares. In (1) the potentially troublesome term $z^{2-2b}w^2$ can equivalently be replaced by the fixed inertia minus the inner inertia with prefactor of order $2b-2$, by the two-center formula. Thus only already known coefficients are needed. The third derivative of an algebraic germ cannot have a simple pole in a Puiseux expansion. This excludes the linear alternative.

## Two equally fast inner poles

It remains to consider $r_{13},r_{23}$ both of order $-1$, so $r=r_{12}$ is a unit, $r_*=B=m_1m_2/U$. Now replace $v$ by $z(q_3-Q_{12})$, where $Q_{12}$ is the center of the first two bodies. Use
$$
 m=m_1+m_2,\quad T=m+m_3,\quad
 \alpha=m_2/m,\quad\beta=m_1/m,\quad
 \delta_1=\alpha,\quad\delta_2=-\beta,\quad
 \omega^2=m/B^3.
$$
Let $l_i=z r_{i3}$ for $i=1,2$, $L_i=z^b r_{i4}$ for $1\le i\le3$, and define
$$
 \begin{split}
 F&=\sum_{i=1,2} m_i m_3/l_i,\qquad
 G=\sum_{i=1}^3 m_i m_4/L_i,\qquad
 r=B/(1-(zF+z^bG)/U),\\
 R&=m_3\left((v-\beta u)/l_2^3-(v+\alpha u)/l_1^3\right),\\
 S&=m_4\left((w-z^{2b-2}x_2)/L_2^3-(w-z^{2b-2}x_1)/L_1^3\right).
 \end{split}
$$
Here $x_i=z(q_i-Q)$ as before. Direct substitution gives
$$
 \begin{split}
 u''&=h^2(-m r^{-3}u+z^3 R+z^{b+2}S),\\
 (r^2)'''&=h^2\left[-\frac{2m}{m_1m_2}(zF+z^b G)'
         +z(2u\cdot R'+6u'\cdot R)+z^b(2u\cdot S'+6u'\cdot S)\right].  \tag{3}
 \end{split}
$$
The acceleration of $v$ has only the interactions with 3 and 4, of orders at least $3$ and $b+2$ inside the factor $h^2$. All the displayed expansions use the **frozen** $z$. Write
$$
 u_0=A u_*,\qquad v_0=v_*+\tau d,\qquad w_0=C w_*,
 \qquad A(0)=C(0)=1.
$$
The scalar $C$ is affine, $A$ is affine if $h\to0$, and otherwise $A=c_+ e^{i\omega\tau}+c_-e^{-i\omega\tau}$. These assertions follow from the vector equations and the identically null squares of $u_0,w_0$. Set
$$
 a=v_0^2,\quad p=2u_*\cdot v_0,\quad D=2w_*\cdot v_0,\quad H=2w_*\cdot u_*\ne0 .
$$
Here $p,D$ are affine. The two sets of leading squares are
$$
 \begin{split}
 l_{i,0}^2&=a+\delta_i A p,\qquad i=1,2,\\
 L_{i,0}^2&=C B_i,\quad B_i=(m_3/T)D+\delta_i A H,\qquad i=1,2,\\
 L_{3,0}^2&=C B_3,\quad B_3=-(m/T)D.                            \tag{4}
 \end{split}
$$
All five are nonzero initially.

We record one rule for extracting the two orders in (3). Through orders strictly less than $b$, the coefficients of $u,v,w$ and the two inner spectator squares use no exterior force or potential. Given a path avoiding the zeros of the two leading $l_i^2$, they extend analytically along it. Indeed the position equations after eliminating $r$ solve successively constant-coefficient linear equations with forcing from earlier coefficients, with denominators from $l_{i,0}$ only. The leading homogeneous operators are the free equation and, only if $h=1$, the oscillator. The coefficient at order $b$ of $r^2$ is $2B^3G_0/(m_1m_2)$ plus terms with this same continuation property. In (3) the terms multiplied by $z$ need only coefficients through $b-1$. Thus at a point on such a path where the exterior squares vanish, the only potentially singular terms at order $b$ are those displayed below with $G_0,S_0$. This argument permits any rational $b>1$, including integer resonances with earlier coefficients.

### Fast clock

Here $\gamma>0$. By the affine-motion consequence, $A,D$ must be independent as affine functions. In particular the three $B_i$ are nonzero pairwise nonproportional affine functions, so there are at least two distinct finite zeros among them.

At order one (3) gives $F_0'''=0$. The function $F_0$ must be constant by continuation to infinity. If one of the two $l_{i,0}^2$ is nonconstant, so is the other, and their weighted reciprocals cancel identically since both tend to zero at infinity. Thus the two polynomials are proportional. We claim that at least one of the finite zeros of the $B_i$ is not a zero of either $l_{i,0}^2$.

* Constant inner squares impose no exceptional points. If the proportionality factor is not one, their difference is a nonzero multiple of $A p$ and both squares are proportional to it. No $B_i$ vanishes at a zero of $A$ by independence of $A,D$. The affine $p$ excludes at most one more point.
* If the inner squares agree, $p=0$. The affine vector $v_0$ takes values in the orthogonal plane of the null vector $u_*$. The dot product on this plane has rank one. Hence $a$ is the square of an affine function and excludes at most one finite point.

At the selected zero, if $C\ne0$ precisely one exterior reciprocal has a square-root singularity. If $C=0$ precisely one has a simple pole and the other two have only inverse square roots. Thus $G_0$ cannot be holomorphic there on any branch. But $h^2$ has positive order in (3), so at order $b$ the right side extends holomorphically to this point by the coefficient rule. This would force $G_0'''$ and hence $G_0$ to extend. The contradiction excludes the fast clock.

### Natural clock

Now $h=1$. The order-one equation in (3) reads
$$
        \frac{2B^3}{m_1m_2}(F_0'''+\omega^2F_0')
           =2u_0\cdot R_0'+6u_0'\cdot R_0.                       \tag{5}
$$
Here is the zero comparison used twice below. Given a nonzero rational function $T_1(\tau)$, the equation $A(\tau)=T_1(\tau)$ has infinitely many solutions away from the zeros and poles of $T_1$. Clear denominators. The resulting exponential polynomial has order at most one. If it had only finitely many zeros, Hadamard factorization would make it a polynomial times a single exponential. This contradicts linear independence of distinct exponentials over polynomials, since the constant frequency and at least one nonzero frequency occur. Except at finitely many points these zeros are simple, or $T_1$ is a constant critical value of $A$ and all are double. Indeed a repeated zero gives
$$
                 (T_1')^2+\omega^2 T_1^2=4\omega^2 c_+c_- .
$$
An identity of rational functions here forces constancy by examining finite poles and infinity. At a critical point $A''=-\omega^2 A\ne0$.

For either the order-one term with $F_0,R_0$ or the order-$b$ term with $G_0,S_0$, consider a single contributing edge $i j$, $i=1,2$ and $j=3,4$. Suppose its leading square is $a_1+\delta_i p_1 A$ with $p_1$ nonzero at the chosen zero, and the other spectator squares at that order are nonzero. At a simple zero the third derivative on the left has pole order $7/2$ against at most $5/2$ on the force side. At a double zero with constant target, use $\xi=\tau-\tau_*$ and write the square as $S_e\xi^2+\cdots$, $S_e=-\omega^2\delta_i p_1(\tau_*)A(\tau_*)/2$. At order $\xi^{-4}$ the contributions on the two sides are
$$
     -\frac{12B^3m_i m_j}{m_1m_2\sqrt{S_e}},\qquad
     -\frac{3\sigma_i p_1(\tau_*) A(\tau_*)}{S_e^{3/2}},
     \qquad \sigma_1=-m_j,\quad \sigma_2=m_j.
$$
The second formula uses $2u_0\cdot(v_0+\delta_i u_0)=A p$ in the inner comparison and $2u_0\cdot w_0=A C H$ in the exterior one. Because $\sigma_i=-m\delta_i m_i m_j/(m_1m_2)$, the left coefficient is twice the right coefficient, again impossible. This comparison is independent of the signed square root.

If $a,p$ are both nonzero as functions, the two nonzero rational targets $-a/(\delta_i p)$ are different. Equation (5) now fails by the comparison at a zero avoiding the finitely many zeros of $ap$. If $a$ vanishes identically, $p$ cannot. The two leading inner squares are $\delta_i A p$ and
$$
 F_0=c_0(Ap)^{-1/2},\qquad
 u_0\cdot R_0=-m F_0/(2m_1m_2)
$$
with $c_0\ne0$, because the two length squares have negative real ratio. Equation (5) becomes
$$
 F_0'''+\tfrac32\omega^2F_0'+\omega^2(A'/A)F_0=0 .
$$
A zero of $Ap$ is impossible by the leading order of the third derivative. Thus $p$ is constant and $A=e^{\pm i\omega\tau}$. The left side divided by $F_0$ is then $\pm3i\omega^3/8$, a contradiction.

It remains that $p=0$. The inner squares $a$ are then a nonzero polynomial and exclude only finitely many points, regardless of whether their reciprocal contributions cancel. In (4) the targets $-(m_3/T)D/(\delta_i H)$ are nonzero rational functions with distinct values away from the zeros of $D$. Select a zero of $B_1$ avoiding the finite zero sets of $a,C,D$. At this zero $B_2,B_3$ are nonzero. In the order-$b$ equation the only potentially singular terms are
$$
        \frac{2B^3}{m_1m_2}(G_0'''+\omega^2G_0')
         \quad\text{and}\quad 2u_0\cdot S_0'+6u_0'\cdot S_0
$$
on the respective sides, by the coefficient rule. The same simple- or double-zero calculation with $p_1=C H$ gives the final contradiction. This proves the proposition.

## Global consequence

If **every** component at infinity has precisely three generic homogeneous zeros forming a triangle, then a distance surface is impossible. Each component must be the whole smooth conic cut out by inertia in the coordinate plane of the three remaining homogeneous lengths. Different such conics are disjoint since two distinct exterior stars share just one edge and a single nonzero square cannot satisfy the inertia equation at infinity. The support of a projective hyperplane section of an irreducible surface is connected, so the triangle is the same on every component. On a projective normalization each of its three physical lengths is regular in the affine chart and has no divisorial pole at infinity by the proposition. A finite normalization has no exceptional curves over points. On a normal variety a rational function regular in codimension one is regular, and a regular function on a projective irreducible variety is constant. Thus all three triangle lengths are constant.

The three inner terms in the potential therefore have a fixed sum. Taking the limit on that conic shows that their sum is $U$ since the exterior reciprocals vanish. On the physical arc all three exterior terms are strictly positive. This contradicts the same potential identity.
