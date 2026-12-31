# A tight triple of comparable size

This proves the last alternative of the [uniform collision-gap argument](compactness.md). It uses the three-body theorem, the projection of the tidal potential at one frequency, and a separate frequency parity argument in the equal-mass limit. The cluster need not be planar before taking the limit.

## A limiting central configuration

Consider a triple of diameter comparable to $\epsilon=1/U$ with its other body separated, in the putative sequence of that argument. We have already ruled out any instant with diameter divided by $\epsilon$ diverging. Consequently the three internal distances divided by $\epsilon$ are uniformly above zero and bounded, at every time of every late member. Let $R$ point from the triple center to the fourth body.

At an arbitrary interior instant subtract the triple center, divide the three internal positions by $\epsilon$, and speed up time using $dt/d\tau=\epsilon^{3/2}$. The initial positions and scaled velocities are bounded. In a convergent subsequence the limiting internal motion obeys the ordinary three-body equations. The scaled potential and twice kinetic energy are both constant and equal to one, since the outer potential and center speeds are bounded before scaling. This limit is defined on the entire real $\tau$-line by continuation, with bounded positions, speeds and positive separation. The internal inertia has zero second derivative, hence is constant. By [Moeckel's three-body theorem](https://doi.org/10.3934/dcdss.2008.1.631), or [the two-pattern argument](../two-modes.md), this is a circular relative equilibrium. In particular it is either a line or an equilateral triangle. For the latter classification, the triangle has two independent centered scalar columns, so its label force matrix is scalar on the centered plane. Its off-diagonal entries force all three edge lengths equal.

The limiting rotation normal, up to sign, is the same at every slow instant. Indeed the physical angular momentum about the triple center divided by $\sqrt\epsilon$ has derivative $O(\epsilon^{3/2})$, since internal torques cancel and the tidal acceleration is $O(\epsilon)$. Its limiting magnitude is nonzero by the limiting circular orbit. We shall show at every chosen instant that the limiting $R$ must be parallel to this fixed normal. This contradicts the outer circular motion.

## Normalizing the frame

Use the analytic arc prescription of [the common setup](compactness.md) at this one instant. One can change the unit of length from $\epsilon$ to a comparable scale $l$ to normalize the limiting internal angular speed to one. More precisely, for the given masses take the corresponding unit-speed reference central configuration $a_i$ in the horizontal plane. Use the same orientation of the triangle or the same ordering of the line as in the limit. Choose $l$ so the scaled internal inertia at zero equals the reference inertia. The reference triangle is equilateral of side $M^{1/3}$, with $M$ the triple mass. The collinear reference for a given ordering varies analytically with masses by strict positive definiteness of the Hessian of $U_c+P$ on the ordered line, where $U_c$ is the triple potential and $P$ its half-inertia. The sum of the differentiated equilibrium equations enforces centering. This construction also follows by the implicit function theorem applied after choosing the original analytic arc. The scale has a fixed nonzero ratio to $\epsilon$ in the limit. Reparametrize to fractional powers of $l$.

Let $\xi_i$ be scaled positions measured from the triple center, in inertial axes, and use $dt/d\tau=l^{3/2}$. In coordinates turning at constant unit speed set $\xi_i=R_\tau x_i$, where $R_\tau=\exp(\tau J)$ turns the horizontal plane and leaves the vertical axis fixed. The reference vectors $a_i$ are independent of $\tau$, analytic in the arc parameter and centered using the actual masses. The limiting scaled positions are $R_\tau a_{i,*}$ with a star denoting a limiting value. In the triangle case choose constant initial axes along the initial configuration plane, and choose horizontal phase so that $\langle x(0)-a,Ja\rangle_m=0$. Here $\langle\ ,\ \rangle_m$ denotes the mass inner product on the three labels. In the line case write $a_i=c_i e_1$. Choose the first axis along $\sum m_i c_i \xi_i(0)$ and the second along the transverse projection of its initial time derivative. They are well defined near the limit. These conventions are analytic and leave no initial infinitesimal tilt of the rigid line.

The interaction and the constant scaled potential are
$$
 T=l\sum_{i=1}^3\frac{m_i m_4}{|R-l \xi_i|}=l T_0(R)+\sum_{k\ge2}l^{k+1}T_k(R,\xi),\qquad U_c+T=\text{constant}.
$$
The degree-one term vanishes by centering. The term $T_k$ is homogeneous of degree $k$ in $\xi$. In these coordinates
$$
 \xi_i''=(\nabla_m U_c)_i+(\nabla_m T)_i,\qquad R''=O(l^3).
$$
Here $\nabla_m$ is the gradient on the centered space in the mass metric. The outer acceleration divided by $l^3$ is analytic with leading part the monopole, independent of $\xi$. The initial $R'$ is $O(l^{3/2})$. Thus all exterior coefficients through order three are polynomials of time. The term $lT_0$ has only polynomial time dependence through order four.

## A useful scalar identity at the first tidal harmonic

Use
$$
 P=\tfrac12\sum m_i|\xi_i|^2,\quad E_c=\tfrac12\sum m_i|\xi_i'|^2-U_c,\quad H=U_c+P .
$$
Exact differentiation gives
$$
 P''=2E_c+U_c+\sum_{k\ge2}k l^{k+1}T_k,\qquad
 E_c'=\sum_{k\ge2}l^{k+1}\big(T_k'-(\partial_R T_k)R'\big).
$$
Consequently all coefficients of $H$ strictly below order three are polynomials in fast time. At order three its only possible nonzero frequencies are $\pm2$. For the cubic interaction at order four we will check a parity condition excluding any contribution from the quadratic interaction to frequency three.

If $p_k$ is the coefficient at frequency $+k$ of $T_k(R_*,R_\tau a_*)$, with no lower interaction contributing at that frequency at order $k+1$, the three identities give at that order and frequency
$$
 [E_c]=p_k,\quad [U_c]=-p_k,\quad [P'']=(k+1)p_k,\qquad
 [H]=-\big(1+(k+1)/k^2\big)p_k . \tag{1}
$$
These equalities refer to the whole polynomial multiplying the exponential. Inverting the second derivative on the nonzero-frequency space gives a constant polynomial here. We will show that the left side for $H$ must be zero at the required harmonic. The smooth potential $H$ has zero gradient at every $a$, and its value there depends only on the masses.

## A collinear limiting orbit

Use the label force matrix $A$ at the limiting equilibrium on centered lists, so acceleration is $-A$ applied to a coordinate list. It has eigenvalues $1,\lambda$ with eigenvector $c$ for the first. We have $\lambda>1$. To see this, order the labels and write $d=c_3-c_1$. Subtract the endpoint equations to obtain
$$
 1=(m_1+m_3)/d^3+(m_2/d)\big((c_2-c_1)^{-2}+(c_3-c_2)^{-2}\big)>M/d^3.
$$
The 13 entry of $A$ minus the centered projection is $m_3(1/M-1/d^3)>0$. A nonzero vector orthogonal in mass metric to both the constant list and $c$ has the same nonzero sign at its two ends. The spectral decomposition therefore gives $\lambda-1>0$.

Suppose the first correction $x-a$ has order $p\le3/2$. Its leading coefficient $Y$ solves the homogeneous linearized rotating equations because the external forcing starts at order three. It is centered for the limiting masses. On the $c$ label, normal data vanish by our choice of axes. The planar radial and tangential coordinates solve $X''-2Y_t'-3X=0$, $Y_t''+2X'=0$. The radial component is zero: the coefficient of $U_c-U_c(a)$ at $p$ is constant in time by the potential equation and the absence of a varying monopole term before order $5/2$, and that of $P-P(a)$ is initially zero. These subtractions use the reference for the current masses along the arc. Their sum has zero variation at this order because $H$ is critical at $a$. Thus $X$ is constant and zero. The tangent component vanishes by the equation and the phase choice.

On the other label the horizontal equations are
$$
 X''-2Y_t'=(1+2\lambda)X,\qquad Y_t''+2X'=(1-\lambda)Y_t ,
$$
and the vertical equation is $Z''=-\lambda Z$. The second variation of $H$ on this label is the diagonal form $(1+2\lambda,1-\lambda,1-\lambda)$. At order $2p$ the entire variable part of $H$ is one half this quadratic applied to the first correction. It cannot have an exponential with nonzero real part and its only allowed nonzero frequencies are $\pm2$.

Indeed the planar characteristic polynomial in the frequency square $u$ is
$$
 u^2+(\lambda-2)u+(1+2\lambda)(1-\lambda).
$$
It has one negative root and its positive root exceeds $\lambda$, by evaluating at $\lambda$. A growing or decaying real exponential gives a nonzero doubled exponential in the quadratic form, since on its real eigenvector the value equals the squared exponent times the positive Euclidean square, by skewness of the Coriolis term. Of the remaining oscillatory modes take the largest present positive frequency. It exceeds one. Its doubled frequency has nonzero coefficient: for the vertical mode this is immediate, and in the planar mode the two entries are in quadrature with opposite signs in the quadratic form. No other product can cancel that highest frequency. Hence $Y=0$, a contradiction.

Thus the first correction is above $3/2$, and the order-three coefficient of $H-H(a)$ vanishes. Equation (1) gives $p_2=0$. Since the mass quadrupole on the limiting line has just one positive principal value, this requires $R_*$ parallel to the rotation normal.

## Noncollinear triangle with unequal limiting masses

At the equilateral reference, the Hessian $L$ of $H$ on planar centered corrections, viewed as a self-adjoint operator in the mass metric, is
$$
 \langle Y,LY\rangle_m =
 3\sum_{i<j}\frac{m_i m_j}{|a_i-a_j|^5}
  ((a_i-a_j)\cdot(Y_i-Y_j))^2 .
$$
The radial and tangential eigenvectors $a,Ja$ have eigenvalues 3 and 0 respectively. On their orthogonal complement, called the shape plane here, $L$ has positive eigenvalues $\alpha,\beta$ with
$$
 \alpha+\beta=3,\qquad
 \alpha\beta=\frac{27}{4M^2}\sum_{i<j}m_i m_j .
$$
For the trace, each rank-one term has trace $3(m_i+m_j)/M$. For the square trace, distinct edges have unit-direction dot product of magnitude $1/2$ and share a single label. This gives $\operatorname{tr} L^2=18-27\sum_{i<j}m_i m_j/(2M^2)$. The formulas follow. In particular $\alpha\ne\beta$ for unequal limiting masses. The shape plane is invariant under $J$.

Let $p$ be the first order of the vertical coordinate and $b$ the first order of planar $x-a$, with order infinity for an identically vanishing correction. Suppose $h=\min(b,2p)\le3/2$. If $h=2p$, the first vertical coefficient is $z_i=(w\cdot a_{i,*})\sin\tau$ for a nonzero real planar vector $w$. Indeed the vertical displacement starts at zero and satisfies the frequency-one linear equation, since the equilateral label force is the identity on centered lists. The centered triangle spans the two-dimensional centered label space. If $h<2p$ use $w=0$. In the next displays the masses and reference are their limiting values.

Let $Y$ be the coefficient of planar $x-a$ at order $h$, possibly zero, and set
$$
 W_i=\tfrac12 w(w\cdot a_i)\sin^2\tau,\qquad S=Y+W .
$$
A change in a squared edge length at order $h$ is $2(a_i-a_j)\cdot(S_i-S_j)$. The planar equation and scalar constraints imply
$$
 Y''+2JY'=LS,\qquad \langle a,S\rangle_m=0,\qquad
 [H-H(a)]_{2h}=\tfrac12\langle S,LS\rangle_m . \tag{2}
$$
For the first and third identities, write $H$ as a sum of functions of squared lengths. Each is stationary at its own equilateral value. The linearization of its planar gradient and first nonzero Taylor term therefore use exactly the squared-length changes just computed, including the $W$ term. The vertical terms do not change that gradient at a lower order. For the middle identity use the potential, the initial half-inertia normalization and criticality as in the line case. The argument uses the actual mass-dependent reference at each parameter, so lower-order mass variations introduce no error terms at these leading orders.

On the shape plane the characteristic exponents $\lambda$ satisfy $\lambda^4+\lambda^2+\alpha\beta=0$. The purely imaginary ones have absolute frequency strictly below one. For a nonzero eigenvector $v$ at exponent $\lambda$,
$$
 \langle v,Lv\rangle_m\ne0
$$
with complex bilinear extension: in a principal orthonormal basis write $v=(1,(\lambda^2-\alpha)/(2\lambda))$ up to a sign on the second coordinate. The value is $(\alpha-\beta)\lambda^2/(\lambda^2-\beta)$. This also applies to the top polynomial coefficient of a generalized mode. The forced terms of (2) have frequencies zero and two. Thus all exponentially growing or decaying shape modes are absent. Otherwise take an extreme exponent of maximal positive real part or minimal negative real part, breaking ties by imaginary part. Its doubled exponent cannot cancel in the quadratic form, in contradiction to the constraints after (1).

If $w\ne0$, consider frequency $+2$ in (2). There is no resonance at two. At this frequency the vector $LS_2=(-4+4iJ)Y_2$ belongs to a single complex eigenspace of $J$ in the shape plane. It is nonzero. Indeed if $LS_2=0$, the radial condition and kernel of $L$ give $S_2$ proportional to $Ja$. Then $Y_2=S_2-W_2$ would have all columns on the same null line, the kernel of $-4+4iJ$. Since the columns $a_i$ span the real physical plane, the matrix mapping them to $Y_{2,i}$ would be a multiple of $J$ plus a nonzero multiple of $ww^{\mathsf T}$. Its bilinear value on the null generator twice cannot vanish, since a nonzero real $w$ is not orthogonal to a complex null line. This is impossible for a map with image in that null line.

As $LS_2$ is a nonzero circular vector on the shape plane, $\langle LS_2,L^{-1}LS_2\rangle_m\ne0$ there, proportional to $1/\alpha-1/\beta$. Hence $\langle S,LS\rangle_m$ contains frequency four. All remaining oscillations have frequency at most one, and the tangent kernel contributes nothing. This contradicts the permitted frequencies at $2h\le3$. Thus $w=0$.

In this last case $Y$ is homogeneous. Its radial part is zero by (2), and its tangent part is then constant and zero by the initial phase. The largest positive shape frequency present would produce a nonzero doubled frequency strictly between zero and two, by the same eigenvector calculation including possible polynomial factors. Thus $Y=0$, again a contradiction. We have proved $h>3/2$.

The order-three term of $H-H(a)$ is therefore zero. By (1), $p_2=0$. For an equilateral triangle in the plane the two planar principal second moments agree only for equal masses: the mass covariance is proportional to the sum of the three edge projectors with weights $m_i m_j$. The doubled directions of those three edges form the three cube roots of unity up to phase. A positive weighted sum vanishes only with equal weights. For unequal masses $p_2$ is a nonzero constant times the square of the complex horizontal projection of $R_*$. This proves the axial conclusion.

## Equilateral triangle with equal limiting masses

Here the planar shape frequencies are complex and the preceding doubled-mode test on a circular vector would lose its coefficient. Instead use parity of the exponents of the exponential polynomials. For an exponent $\lambda$ give it the real number
$$
 c(\lambda)=\operatorname{Im}\lambda+\sqrt{2}\operatorname{Re}\lambda .
$$
Addition of exponents adds these numbers. The shape exponents are $\pm 1/\sqrt{2}\pm i$, so their numbers are even integers. The radial and phase block has exponents zero and $\pm i$. The vertical block has exponents $\pm i$.

At every order below four, planar coefficients of $x$ have even numbers and vertical coefficients have odd numbers. The proof is by induction on fractional orders. Planar nonlinear terms use an even number of vertical entries and vertical terms an odd number, by reflection in the plane. Mass parameters and reference vectors are constant in time. Up to this order the only external gradient comes from the quadrupole. The horizontal projection of $R_{-\tau}R$ has frequencies $\pm1$ at leading order and any higher exterior coefficients needed here only multiply them by polynomials. Its vertical projection is polynomial. The projected tide is a linear combination of the identity and the projector along $R_{-\tau}R$. Thus it obeys the same parity rule, including in the centered gradient. The smallest-order violation could only come from a free planar radial mode at $\pm i$, as all other homogeneous solutions have the required parity.

That mode is impossible. The linearization of $U_c$ at the limiting reference is minus the mass pairing with $a$. Its harmonic at $\pm i$ from a planar radial mode has a nonzero radial coefficient, since the radial and phase equations force a purely tangential solution at those frequencies to vanish. The other potential terms at that order use lower coefficients and have even numbers, including the quadrupole. The monopole has only polynomial coefficients through order four. Constancy of the scaled potential eliminates the mode. If masses vary along the arc, centering can be imposed by subtracting the mass mean from each list. The translational components at a new order are then determined by earlier coefficients and obey the same parity, since the masses have number zero.

At order four the criticality of $H$ means its variable part uses only lower-order coefficients of $x-a$. Reflection and parity give only even numbers. The degree-two interaction also has only even numbers at that order. The first possible contribution at frequency three is therefore exactly (1) with $k=3$, so $p_3=0$. For equal limiting masses the equilateral triangle is centered at its geometric center. The sum of the cubes of its three complex planar coordinates is three times the cube of any one of them. In the degree-three interaction the highest frequency comes only from the cubic term in the scalar projection. Thus $p_3$ is a nonzero constant times the cube of the horizontal projection of $R_*$ in complex coordinates. It can vanish only for an axial exterior displacement.

All cases force the exterior displacement at the chosen instant onto the fixed limiting normal. The limiting outer circle contradicts this, excluding the comparable triple.
