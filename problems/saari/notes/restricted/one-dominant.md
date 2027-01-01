# One dominant primary and successively smaller satellites

**Theorem proposed for review.** Fix $k\ge2$ and $A\ge1$. In the spatial Newtonian problem with $k+1$ positive masses in decreasing order $m_0,\ldots,m_k$, there is a $\delta>0$ depending only on $k,A$ with the following property. Suppose
$$
       \max_{0\le j<k}m_{j+1}/m_j<\delta,\qquad
       \frac{\max_{i<j}r_{ij}}{\min_{i<j}r_{ij}}\le A
                 \quad\text{at one instant}.
$$
If scalar inertia about the barycenter is constant on a collision-free interval of positive duration containing that instant, the motion is a relative equilibrium. For $k\ge5$ **there is no such motion**. The proof treats arbitrary relative orders among the small mass ratios. It gives no numerical threshold.

**Consequence for two possibly comparable leading masses.** Combined with the [two-leading-mass theorem](hierarchy.md), for each $N\ge3$ and $A$ there is a $\delta>0$ such that
$$
       m_1\ge m_2\ge\cdots\ge m_N>0,\qquad
       \max_{2\le j<N} m_{j+1}/m_j<\delta
$$
and the same one-instant bound on distance ratios imply the same rigidity, **with no restriction on $m_1/m_2$**. For $N\ge8$ there is no such motion. We have changed the indexing in this corollary. Indeed from any contrary sequence approaching zero ratios one could take a subsequence with the second-to-first mass ratio tending to some number in $[0,1]$. A positive limit is covered by the two-leading-mass theorem and a zero limit by the theorem here.

The limiting Newtonian problem at a single dominant body is very degenerate. At first the satellites may run on independent Kepler orbits. We show that their circles must coincide, exclude all fast oscillations in a rotating frame, and then examine a time scale on which the first satellite acts on all the others. The proof distinguishes three issues that are especially important for unequal small masses. A new Kepler orbit can enter at exactly the same order as a mutual force. A tilt in one orbital plane may have much smaller weight than an eccentricity in another. Finally a slow motion of a lighter body can have the same kinetic energy as a still slower motion of a heavier one.

## 1. Selecting an arc

Assume one of the conclusions fails for arbitrarily small mass ratios. Set $G=m_0=1$ and the shortest distance at the given instant to one, and translate that instant to time zero. Use inertial axes and write $y_i$ for the vector from the primary to satellite $i$. The [relative speed bound](../rate.md) gives bounded initial velocities, so after passage to a subsequence all data converge and the limiting positions are distinct. Use semialgebraic curve selection as in the [two-leading-mass proof](hierarchy.md), selecting a strictly positive angular momentum deficit for a failure of rigidity. Write $u$ for the parameter of the resulting analytic arc and
$$
 m_i=a_i u^{d_i}+\cdots,\qquad a_i>0,\qquad 0<d_1<d_2<\cdots<d_k .
$$
The dots denote higher powers of $u$. We keep the primary-relative positions as variables, including at zero mass. Write $M=1+\sum_i m_i$, where sums over satellite indices run from 1 to $k$. With $D=d/dt$, $s_i=y_i\cdot y_i$, $r_i=\sqrt{s_i}$ and $d_{ij}=|y_i-y_j|$ we have
$$
 \begin{aligned}
 D^2 y_i&=-y_i s_i^{-3/2}+f_i,\qquad
 f_i=\sum_{j\ne i}m_j(y_j-y_i)d_{ij}^{-3}-\sum_jm_j y_j s_j^{-3/2},\\
 I&=\sum_i m_i s_i-M^{-1}\Big|\sum_i m_i y_i\Big|^2,\\
 (D^3+s_i^{-3/2}D)s_i&=6D y_i\cdot f_i+2y_i\cdot D f_i .
 \end{aligned}                                                       \tag{1}
$$
The last identity follows by differentiating the squared radius three times. The subscript $ij$ distinguishes length from a mass order $d_i$. All real-time expansions are on a common collision-free interval by analytic dependence. Complex identities use bilinear scalar products.

## 2. Every limiting satellite runs on the same circle

We use the mechanism of the [common-circle argument for comparable satellites](../../checks/jets/dominant-primary.md), with a different order selection. Denote the limiting Kepler motions by $Y_i(t)$. The first has constant radius by the coefficient of $I$ at $d_1$, hence is circular. Suppose $j>1$ is the first label failing to run on the same oriented circle.

Put $L=d_1+d_j$. Every label $i$ with $d_i<L$ has a circular limiting Kepler motion. To see this, work in increasing order of $i$, using the already known common circle for labels below $j$. In the coefficient of $I$ at $d_i$, every contribution except $a_i |Y_i|^2$ is an exponential polynomial. Indeed, among labels below $i$, any direct interaction involving a label at least $j$ first enters the mass-weighted sum at order at least $L$. All remaining interactions are expanded about fixed separations on the common circle. The same holds for the indirect term, or directly by using the positive masses multiplying it. More explicitly, for a label $h<i$ needed through order $d_i-d_h$ in position, an interaction with a label $l$ uses its coefficients only up to order $d_i-d_h-d_l$. This is negative if $\max(h,l)\ge j$ and $h\ne l$. A self contribution from the indirect sum uses just the Kepler force at that label. The single-orbit linearization about a circle becomes constant in a frame rotating with that circle. Its inverse on exponential-polynomial forcing gives exponential polynomials, with polynomial factors allowed. This proves the claim by induction on power and label, including the products in the center-of-mass term.

For the Kepler motion $Y_i$, $s=|Y_i|^2$ solves $D^2s=4E+2/\sqrt{s}$, with constant specific energy $E$. If $s$ is an exponential polynomial the identity $s(D^2s-4E)^2=4$ makes it a unit in a polynomial ring in $t$ with Laurent exponential variables. Use a basis of the finitely generated additive group of exponents and independence of polynomial multiples of distinct exponentials. Thus $s$ is a constant times a single exponential. A nonzero rate is impossible by direct substitution. This proves circularity for all labels of mass order below $L$, including label $j$.

The first possible changing distance enters at $L$. At this order there is only one pair with a possibly non-entire contribution, the pair $1,j$. A new label $l$ with $d_l=L$ may also enter, and we have made no assumption on its limiting Kepler orbit. Terms involving a constant-distance pair use only lower-order coefficients of already present labels, which are entire in complex time, since the pair and the individual radii have constant leading lengths. The estimates of required orders above still apply at equality, where only unperturbed motion is used in the new mutual force. The indirect terms and the correction to the barycenter use no varying inverse pair length.

Write $n_i=|Y_i|^{-3/2}$ for the circular frequencies of labels $1,j$, and use the abbreviations
$$
 \begin{aligned}
 H&=(Y_1-Y_j)^2,\qquad g=H^{-1/2},\\
 V_{ij}&=(Y_j-Y_i)g^3,\qquad
 A_{ij}=6D Y_i\cdot V_{ij}+2Y_i\cdot D V_{ij}
 \end{aligned}
$$
with the latter definitions used in both orders for the pair. Apply $(D^2+n_1^2)(D^2+n_j^2)$ to the coefficient of $D I$ at $L$. By (1), the following expression must agree on the initial arc with an entire function of time:
$$
 \begin{aligned}
 &a_1a_j\big[D^2(A_{1j}+A_{j1})+n_j^2 A_{1j}+n_1^2 A_{j1}\big]\\
 &\hspace{8mm}{}+a_l(D^2+n_1^2)(D^2+n_j^2)D|Y_l|^2 .
 \end{aligned}                                                       \tag{2}
$$
Omit the last term if the label $l$ does not exist. For example the non-entire part for satellite $1$ comes from $(D^2+n_1^2)[u^{d_j}]D s_1$ and equals $a_j A_{1j}$ modulo entire functions. The highest coefficient of $s_1^{-3/2}$ in (1) is multiplied by the zero-order derivative of a constant. The same calculation gives the other contribution.

### A Kepler orbit entering at the force order cannot cancel it

Here are the details at the possible singularities in (2). Write $C=(n_1^2-n_j^2)(|Y_j|^2-|Y_1|^2)\ge0$. The pair bracket in (2) is exactly
$$
 2D^3g-C D(g^3)-(n_1^2+n_j^2)Dg
     +4(n_j^2 D Y_1-n_1^2 D Y_j)\cdot(Y_j-Y_1)g^3 .             \tag{3}
$$
Indeed $2Y_1\cdot V_{1j}=(|Y_j|^2-|Y_1|^2)g^3-g$ and $A_{1j}+A_{j1}=2Dg$. For the extra Kepler term write $b=1/|Y_l|$. Its part before multiplication by $a_l$ is
$$
       2D^3 b+2(n_1^2+n_j^2)D b+n_1^2n_j^2 D|Y_l|^2 .
$$

First consider any first real zero of $H$ or collision of the extra Kepler motion, in either time direction. For a real zero of $H$ the radii are equal, $C=0$, and the zero is double since the two velocities cannot coincide at intersection by uniqueness. Thus $g$ has a simple pole and $2D^3g$ dominates (3). A radial Kepler motion has a real collision in one time direction by the radial energy equation. At such a collision $b$ grows as a positive multiple of the remaining time to power $-2/3$ by separation of variables. Its third derivative is singular of order $11/3$. These orders cannot cancel, even at a shared collision. This contradicts (2).

Now suppose the extra Kepler motion is noncircular and has nonzero specific angular momentum of magnitude $h$. It has a real periapsis $t_*$ with radius $r_*>0$. Indeed
$$
  (D r)^2=2E+2/r-h^2/r^2,\qquad D^2 r=h^2/r^3-1/r^2
$$
gives a simple inner turning point reached in finite time in at least one direction, continued through any outer turning point. On $t_*+iy$ the radius remains real and decreases from $r_*$ to zero, since it starts with negative second derivative in $y$ and
$$
            (dr/dy)^2=h^2/r^2-2/r-2E
$$
is positive for $0<r<r_*$. The time in $y$ to zero is finite. With $s$ the remaining distance on this vertical segment, $r\sim\sqrt{2hs}$ by integration. The expansion is analytic in $\sqrt{s}$ by inversion, so $b$ starts with a positive multiple of $s^{-1/2}$. The radial real-collision expansion used above follows in the same way with the cube root of the remaining time.

If there is no such extra motion, take the vertical line through any upper half-plane zero of $H$. Such a zero exists. The planes of the two circles share a line through their center, so
$$
  H=c_0-A_1\cos(pt+\alpha)-A_2\cos(qt+\beta),\quad
                  p=|n_1-n_j|,\qquad q=n_1+n_j .
$$
The two coefficients before absorbing constant terms are the product of the radii times $1+\gamma$ and $1-\gamma$, with $\gamma$ the dot product of the oriented second unit axes after taking the common first axis. Hence $H$ is nonconstant by choice of $j$. If zero-free it would have an entire logarithm with real part bounded above by a constant plus $q|t|$. Fourier coefficients on large circles show this logarithm is affine. Indeed subtracting the upper bound on a circle of radius $R$ gives a function of constant sign with integral of magnitude $O(1+R)$ by the mean-value identity. For each degree $m\ge2$ the magnitude of the Taylor coefficient of the logarithm is therefore $O((1+R)/R^m)$, hence zero. Positivity and boundedness of $H$ on the whole real axis then force constancy. Reality gives the upper half-plane zero.

In either choice of vertical line stop at the first zero of $H$ or the Kepler radius. Write $s$ for the remaining distance, so $D=i\,d/ds$. At a zero of $H$, its imaginary part along this line either vanishes identically or has a simple zero at positive height. This follows from strict increase of $\sinh(qy)/\sinh(py)$ for $0<p<q$, since $x\coth x$ is increasing on positive arguments. In the latter case the path to the zero has stayed in one open half-plane from a positive initial value, so $g\sim K s^{-1/2}$ with $\Re K>0$. In the former case $H$ stays positive to the zero, which has order at most two. For two cosh terms this follows because vanishing of the first two derivatives would require $p\coth(py)=q\coth(qy)$. A single positive frequency is immediate. Thus for a simple zero again $\Re K>0$, and for a double zero $g\sim K/s$ with $K>0$.

At a simple zero the leading contribution from (3) is $2i(1/2)(3/2)(5/2)K s^{-7/2}$. At a double zero it is $i(12K+3CK^3)s^{-4}$. A simultaneous Kepler singularity contributes at order $-7/2$ with the same strictly positive imaginary sign in the leading coefficient. These expansions are differentiable termwise by local power series, and all mass factors are positive. This contradicts (2) in every case. We have proved that all limiting motions use one oriented circle.

## 3. Eliminating the fast oscillations

Choose units so that the limiting common circle has radius one and angular speed one. Both $I$ and the angular momentum $L_{\rm ang}$ have order $d_1$ in $u$, with equal nonzero leading magnitudes. Align the latter analytically along $e_3$. We may set $|L_{\rm ang}|/I=1$ on the whole arc by another analytic change of units tending to the identity. In fact if this ratio is $\omega$, replace $y_i(t)$ by $\omega^{2/3}y_i(t/\omega)$. Let $Jx=e_3\times x$, $x_i=e^{-tJ}y_i$ and $\nabla=D+J$. In (1) use $\nabla$ on vector variables and $D$ on scalars. At order zero $x_i$ is a constant planar unit vector $Q_i$.

The first steps of the [planarity argument](../../checks/jets/planarity.md) use only that every satellite mass vanishes. We give the details and the additional argument needed for distinct orders. Each coefficient of $x_i$ is an exponential polynomial with integer frequencies in $e^{it}$. Indeed the operator on each new unknown is
$$
            D^2+2JD+e_3e_3^{\mathsf T}-3Q_i Q_i^{\mathsf T}.
$$
Its horizontal characteristic polynomial is $\lambda^2(\lambda^2+1)$ and its vertical part is $D^2+1$. Inhomogeneous terms are polynomials in lower coefficients. If a nonzero frequency occurs, let $p$ be its first degree of occurrence in $u$. A term $u^n P(t)e^{imt}$ then has $n\ge p|m|$ by induction, since products add the indices and homogeneous solutions introduce only $m=0,\pm1$. Its **weight** is $n-pm$. Weights are nonnegative and add under multiplication. At weight zero only nonnegative frequencies remain and the coefficients are constant multiples of powers of $z=u^p e^{it}$. Indeed frequency one at degree $p$ is unforced and semisimple, and all higher weight-zero frequencies use the inverse of a nonsingular constant matrix on constant amplitudes.

Let $X_i,S_i$ be the parts of weight zero of $x_i,s_i$, respectively. These are series in $z$, with $D=iz\,d/dz$. At this weight the equations are independent Kepler equations. The specific energy is constant $-1/2$ by its derivative and its value at zero. Thus
$$
             D^2 S_i=-2+2S_i^{-1/2},\qquad S_i(0)=1 .
$$
Writing $h_i=[z]S_i$, one has $[z^m]S_i=(-1)^{m-1}c_m h_i^m$ for all $m\ge1$ with $c_m>0$. Set $c_1=1$. For $m>1$ the multiplier on the left after moving the linear term is $1-m^2$. In each higher binomial term of degree $j$ the sign of the binomial coefficient times the inductive product sign is $(-1)^j(-1)^{m-j}=(-1)^m$, and the term with $j=m$ contributes strictly. This proves the formula. Consequently finite frequency support of $S_i$ implies $S_i=1$. Whenever this holds, $\nabla^2 X_i=-X_i$ gives
$$
    X_i=Q_i+l_i z e_3-\frac{l_i^2}{2\zeta_i} z^2 e_+,\qquad
    e_+=(1,i,0),\qquad \zeta_i=Q_i\cdot e_+ .                       \tag{4}
$$
Indeed the only positive frequencies allowed are vertical frequency one and horizontal frequency two in direction $e_+$, and the coefficient of $z^2$ in $S_i$ determines the latter amplitude.

Suppose $j$ is the first label with $X_j$ nonconstant. Such a label exists by conjugation of the real coefficients at degree $p$. If $j=1$, weight $d_1$ in $I$ gives $S_1=1$. In the primary-relative angular momentum the correction for the moving center has two mass factors. At weight $d_1$ the horizontal angular momentum coefficient at frequency one is therefore $-a_1 l_1 e_+/\zeta_1$ after removal of $u^{d_1}$. This follows from $X_1\times\nabla X_1$ in (4). It must vanish, contradicting the choice of label. Hence $j>1$.

Again set $L=d_1+d_j$. Call a fixed weight finite when only finitely many frequencies occur there, allowing polynomial amplitudes in time. This is equivalent to a finite sum of terms at that weight because $n$ is then determined by $m$. We assert
$$
 \begin{aligned}
 &S_i=1\quad(d_i<L),\\
 &\text{the weights }0\le w<L-d_i\text{ in }x_i,s_i
       \text{ are finite whenever }d_i<L .
 \end{aligned}                                                       \tag{5}
$$
Here are the details of the two inductions.

* For $i<j$ all $X_i$ are constant. Induct jointly on weight $w<d_j$ for these labels. No force from labels at least $j$ enters. The other interactions expand about constant positions, so the equations at this weight have a constant linear left side and finite forcing from lower weights. Only finitely many positive-weight factors can occur, and homogeneous frequencies allow only one degree $n$ at a fixed weight and frequency. This proves finiteness, covering the required range since $L-d_i\le d_j$.
* In increasing label order for $j\le i$ with $d_i<L$, weight $d_i$ of $I$ makes $S_i$ finite. Indeed all other contributions use earlier labels of weights strictly below their bounds in (5). The center correction uses the same bounds since both its mass factors have positive weight. Therefore $S_i=1$, and (4) gives finite $X_i$. To extend finiteness through $w<L-d_i\le d_1$, there is no perturbing force yet. The scalar equation
$$
        (D^3+D)s_i=-(s_i^{-3/2}-1)D s_i+
                        6\nabla x_i\cdot f_i+2x_i\cdot\nabla f_i      \tag{6}
$$
has only products of strictly lower weights in its nonlinear Kepler term at positive weight $w$. This gives finiteness of $s_i$ by induction. Then $(\nabla^2+1)x_i=-(s_i^{-3/2}-1)x_i+f_i$ gives the same for $x_i$, because $s_i^{-3/2}-1$ has positive weight. This proves (5).

At weight $L$ apply $D^3+D$ to $I$. For each $i$ with $d_i<L$, (6) and (5) give a finite contribution apart from possible first mutual forces. In detail, a pair with $d_i+d_h<L$ only uses labels below $j$, and the force uses weights at most $L-d_i-d_h<d_j$. At equality, among pairs with a nonconstant $X$, only $1,j$ occur. Indirect terms and the center correction are finite since they involve no changing pair denominator and use only the ranges in (5). For a new label $l$ with $d_l=L$ the radius series $S_l$ is still unrestricted. Summing both directions of the direct pair force gives $2D$ of its inverse length as in (3). Thus after dividing by $u^L$ the following series is finite:
$$
    2 a_1a_j D\big((X_1-X_j)^2\big)^{-1/2}
              +a_l(D^3+D)S_l .                                   \tag{7}
$$
As before omit the second term when there is no such label.

By (4) the squared distance is $|Q_1-Q_j|^2+(\zeta_1/\zeta_j)l_j^2 z^2$. The first term in (7) is even in $z$. At all sufficiently high odd powers the factor of $D^3+D$ is nonzero, so the coefficient formula for $S_l$ forces $h_l=0$ if this label is present. Now the first term itself must be a polynomial. Expansion of the inverse square root forces $l_j=0$, impossible. We conclude that every coefficient in $u$ of every rotating position is a polynomial in physical time.

All heights vanish identically. Otherwise the first nonzero height coefficient satisfies $(D^2+1)w=0$ since all vertical terms contain a height and the other masses have positive order. This has no nonzero polynomial solution. Analyticity in the original arc gives exact planarity.

## 4. A slow time variable without assuming convergence on long intervals

Write $x_i=r_i e(\theta_i)$ with $e(\theta)=(\cos\theta,\sin\theta,0)$, taking real local lifts of the angles. All coefficients of $r_i,\theta_i$ in $u$ are polynomials in $t$ by analytic composition. Set
$$
 R_i=r_i-1,\qquad b_i=D\theta_i,\qquad c_i=b_i+2R_i,
 \qquad F_i=e(\theta_i)\cdot f_i,\qquad G_i=Je(\theta_i)\cdot f_i/r_i .
$$
Equation (1) gives the exact equations
$$
 \begin{aligned}
 (D^2+1)R_i&=2c_i+N(R_i,b_i)+F_i,\\
 Dc_i&=2\left(1-\frac{1+b_i}{1+R_i}\right)D R_i+G_i,\qquad D\theta_i=b_i,\\
 N(R,b)&=(1+R)(1+b)^2-(1+R)^{-2}-3R-2b .
 \end{aligned}                                                       \tag{8}
$$
Thus $N$ starts at degree two. Each force is a sum of masses times analytic functions near the separated leading configuration.

For this step choose a new exponent $p$ by
$$
        p=\min\bigl(d_1/2,\ \min_i\operatorname{ord}_u c_i(0,u)\bigr)>0 ,
$$
taking the order of zero as infinity. Replace $u$ by its square if needed so all exponents here are integers. In a monomial $u^n t^l$ use weight $n-pl$. We claim that $\theta_i$ has weight at least zero, and $R_i,b_i,c_i$ have weight at least $p$. Equivalently these are bounds on the degrees of the polynomials in time.

Induct on $n>0$ in (8). All of $R_i,b_i,c_i$ start at positive order. In the equation for $Dc_i$ the product uses only lower orders and has weight at least $3p$, since $D$ raises weight by $p$ on surviving monomials. Both forces have weight at least $d_1\ge2p$, using only lower unknown orders due to their mass factors. Integration for $c_i$ loses $p$, and its integration constant has order at least $p$. In the first equation the nonlinear term has weight at least $2p$ and also uses only lower orders. On polynomials the inverse of $D^2+1$ is a finite sum of powers of $-D^2$, so cannot lower weight. This proves the bound for $R_i$, hence for $b_i$, and one integration gives the bound for $\theta_i$.

We may now substitute $t=\tau/u^p$ as a formal identity and put
$$
   R_i=u^p P_i,\qquad b_i=u^p B_i,\qquad c_i=u^p C_i,\qquad
   D=u^p\partial_\tau .
$$
The result is a series in nonnegative powers of $u$ whose coefficients are formal series in $\tau$. Each coefficient of $u^a\tau^l$ comes from one original order, and the substitution is injective. The local analytic functions of the angles are composed in $(u,\tau)$ about the initial values. No long-time convergence of the original arc has been assumed. With dots denoting $\partial_\tau$ the transformed equations have the form
$$
 \begin{aligned}
 P_i&=2C_i+u^p N_1(P_i,B_i,u)-u^{2p}\ddot P_i+u^{-p} F_i,\\
 B_i&=C_i-2P_i,\qquad \dot\theta_i=B_i,\\
 \dot C_i&=2u^p\frac{P_i-B_i}{1+u^pP_i}\dot P_i+u^{-2p}G_i .
 \end{aligned}                                                       \tag{9}
$$
Here $N_1=u^{-2p}N(u^pP_i,u^pB_i)$ is analytic in the indicated arguments. In the two force sums a label $j$ enters only with a factor of order at least $d_j-p$ and $d_j-2p$, respectively. The coefficient of $m_j$ in $G_i$ at unit radii is
$$
 g(\theta_i-\theta_j)=-\sin(\theta_i-\theta_j)
             \bigl(|e(\theta_i)-e(\theta_j)|^{-3}-1\bigr)
                    =f'(\theta_i-\theta_j),\qquad i\ne j ,
$$
where
$$
                  f(x)=\frac{1}{2\sin(x/2)}-\cos x,\qquad 0<x<2\pi .
$$
Use the lift of each difference in this interval locally. There is no self term in $G_i$.

Two scalar identities will be used in (9). Define
$$
      V_i=u^{-p}D x_i=u^p\dot P_i e(\theta_i)+(1+u^pP_i)B_i Je(\theta_i).
$$
Barycentric centering gives
$$
 \begin{aligned}
 \mathcal S&=\sum_i m_i V_i^2-M^{-1}\big(\sum_i m_i V_i\big)^2
                      &&\text{constant in }\tau,\\
 0&=\sum_i m_i\langle Jx_i,V_i\rangle
            -M^{-1}\Big\langle\sum_i m_i Jx_i,\sum_i m_i V_i\Big\rangle .
 \end{aligned}                                                       \tag{10}
$$
Indeed the first is $(2T-2|L_{\rm ang}|+I)/u^{2p}$ with $T$ the barycentric inertial kinetic energy, and the second follows from $|L_{\rm ang}|=I$ and planarity. In particular the coefficient of order $d_1$ in the second gives $B_1|_{u=0}=0$. The first satellite has constant limiting angle in slow time.

## 5. The possible leading slow motions

Put $\Delta=d_1-2p\ge0$ and use a superscript zero for evaluation at $u=0$ in (9). Then
$$
   P_i^0=2C_i^0,\qquad B_i^0=-3C_i^0,\qquad \dot\theta_i^0=B_i^0 .
$$
If $\Delta>0$, all these angles are affine in $\tau$. Some slope is nonzero by the choice of $p$. If $\Delta=0$ the equations for $i>1$ are
$$
                 \ddot\theta_i^0=-3a_1 g(\theta_i^0-\theta_1^0).
                                                                    \tag{11}
$$

### An elementary scalar obstruction

A real solution of $\ddot x=-c f'(x)$, $c>0$, on a subinterval of $(0,2\pi)$ cannot have $\dot x^2$ an exponential polynomial unless it is stationary. The same holds for the one-sided complex formal series of the [collinear array proof](collinear-centers.md) based at any regular real angle, with $\dot x^2$ a finite sum of the designated terms. In both cases $E=\dot x^2/2+c f(x)$ is constant, with the formal constants being complex scalars as before.

Indeed put $r=2\sin(x/2)$, so
$$
  f(x)=1/r+r^2/2-1,\qquad
  \dot r^2=2(1-r^2/4)\big(E-c(1/r+r^2/2-1)\big).
$$
The first equation makes $r$ algebraic over the field of $\tau$ and the exponential variables in $f(x)$. Use their scaled versions in the formal case. If $r$ were nonconstant, choose one coordinate and a zero on a complete curve over the other coordinates as in Section 5 of the collinear array proof. At this zero $f(x)$ has a pole. It is polynomial in $\tau$ and Laurent polynomial in the exponentials, so the chosen coordinate must be infinity, or zero for an exponential variable. The derivation never decreases order there. This contradicts the pole of the right side in the second identity. Constant $r$ gives constant $x$ even at $x=\pi$, since the zero of $\sin(x/2)-1$ there has finite order. This proves the obstruction.

### Excluding drift faster than the square root of the first satellite mass

Let $\Delta>0$ and let $j>1$ be the first label with $B_j^0\ne0$. Below order $\Delta$ in (9) there is no force yet. At these orders $C_i,P_i,B_i$ are constant in $\tau$ for every label. Indeed the equation for $\dot C_i$ uses only lower derivatives, and the equation for $P_i$ uses $2C_i$ plus lower coefficients. The angles are affine. At order $\Delta$ it follows that
$$
      [u^\Delta]\dot B_j=-3 a_1 g(\theta_j^0-\theta_1^0).
$$
In particular $[u^\Delta] B_j$ is not a polynomial in $\tau$. An affine argument of nonzero slope reaches an endpoint of the angle interval in finite time and $g$ diverges there.

For each $i<j$ the expansions of $P_i,C_i,B_i,\theta_i$ are polynomial in $\tau$ through all orders strictly below $d_j-2p$. Indeed no label from $j$ on enters in these orders, all earlier leading angles are constant, and each right side for $\dot C_i$ uses only lower orders because $\Delta>0$. Equation (9) gives the claim inductively by integration. In $V_i$ this gives the same finiteness for $i<j$.

Take the coefficient at $d_j+\Delta$ of $\mathcal S$ in (10).

* Each term with a single mass $m_i$, $i<j$, gives a polynomial in $\tau$. It needs velocity orders at most $d_j+\Delta-d_i\le d_j-2p$, and the upper endpoint is unnecessary since $V_i^0=0$.
* For $i>j$ it needs only orders below $\Delta$ of $V_i^2$. The squared speed is $u^{2p}\dot P_i^2+(1+u^pP_i)^2 B_i^2$, so these orders are constant even for an affine leading angle.
* In the center correction any factor from label $j$ or higher would have order at least $d_j+d_1>d_j+\Delta$. The remaining products use only the polynomial range.
* For $i=j$ the only possible nonpolynomial contribution is $2a_j B_j^0 [u^\Delta]B_j$, by the same formula for squared speed.

Thus constancy in (10) contradicts the nonpolynomial coefficient. This excludes $\Delta>0$.

### Stationarity on the square-root time scale

Now $\Delta=0$. Suppose $j>1$ is the first label with nonconstant $\theta_j^0$. For the labels below $j$, every coefficient of order strictly less than $d_j-d_1$ in (9) is an exponential polynomial in $\tau$. In fact these orders use no label from $j$ on. At order zero the earlier angles are constant and $P_i^0=B_i^0=C_i^0=0$. At a higher order $n$, the unknowns satisfy $[u^n]B_i=-3[u^n]C_i$ plus lower-order terms. The only possible current-order force in $\dot C_i$ is the constant linearization in the angles of $a_1g(\theta_i-\theta_1)$ for $i>1$. Radius corrections have an extra factor $u^p$. Thus the coefficient equations form a constant linear system with forcing polynomial in the lower-order coefficients. This also identifies their unique formal Taylor solutions in $\tau$ with germs of exponential polynomials.

At $d_j$ in $\mathcal S$ the earlier contributions use only this range of orders, since $V_i^0=0$ there. The center correction has at least two mass factors. The only remaining contribution is $a_j (B_j^0)^2$, so this square must be an exponential polynomial. Applied to (11) with $x=\theta_j^0-\theta_1^0$, the scalar obstruction is a contradiction. The formal initial-value solution of (11) is analytic locally because its right side is analytic at the initial angle.

Every angle is therefore stationary at order zero. The distinct differences from the first satellite must be among
$$
                 \pi/3,\qquad \pi,\qquad 5\pi/3 ,
$$
the zeros of $g$. Thus $k\le4$. This proves nonexistence for five or more satellites.

## 6. No remaining slow motion

By the constant-coefficient induction of Section 5, now applied to all labels, each coefficient in (9) is an exponential polynomial. We must still prove exact stationarity. Even at the two angles $\pi/3,5\pi/3$ with equal linear frequencies one cannot infer it just from the quadratic energy.

Suppose that some nonzero exponent occurs. All the exponents lie in the additive group generated by the finitely many characteristic rates of the constant linear system. Polynomial products add rates and solving that system introduces only its characteristic rates. As in the two-leading-mass proof, choose a rational additive functional $\ell$ such that the weights
$$
             n-\ell(\lambda)\quad\text{on}\quad u^n p(\tau)e^{\lambda\tau}
$$
are nonnegative for all terms in (9) and some term with $n>0$ has weight zero. For completeness, take an integer functional positive at some occurring nonzero exponent. The largest ratio of its value to $n$ is attained among first appearances of characteristic rates with positive value. Indeed at a new order all other exponents arise from products of lower terms, with analytic parameter coefficients of nonnegative order. This includes $m_i/u^{2p}$ since $d_1=2p$. Division by the attained maximum gives $\ell$. This argument uses the solved coefficient system for $P,C,B,\theta$ described above. The weights belong to a discrete lattice and terms of weight zero form the one-sided series used in the scalar obstruction.

Use an overbar for weight zero. Projecting (9) gives $\bar P_i=2\bar C_i$, $\bar B_i=-3\bar C_i=\dot{\bar\theta}_i$. The second identity in (10) at weight $d_1$ gives $\bar B_1=0$. Thus $\bar\theta_1$ is constant. For each $i>1$ the angle $\bar\theta_i$ satisfies (11) with bars replacing the superscripts.

Let $j>1$ be the first nonconstant angle of weight zero. There is such a label by attainment and the equations for $\bar P_i,\bar B_i,\bar C_i$. At every fixed weight $w<d_j-d_1$ the series of earlier labels are finite sums. To check this, induct on the discrete weights. At zero they are constant. At the step, the equations for the earlier labels cannot use the later ones since even in $G_i/u^{2p}$ they enter only at weight at least $d_j-d_1$. All earlier zero-weight arguments are constant. Products of strictly smaller positive weights at the given weight have boundedly many factors and finitely many possible weight lists. Thus the forcing in the same constant linear system is finite. Solving gives finite support since for any homogeneous rate $\lambda$ at this weight there is at most one degree $n=w+\ell(\lambda)$, and at every degree the amplitudes are polynomials in $\tau$.

In (10) the velocity series of the earlier labels start at positive weight. Hence the coefficient of weight $d_j$ in $\mathcal S$ uses only the stated finite ranges, except for $a_j u^{d_j}\bar B_j^2$. As $\mathcal S$ is constant in $\tau$, its part at this weight is at most a single constant times $u^{d_j}$. Thus $\bar B_j^2$ is a finite sum of the designated terms. After division by $u^{d_j}$ any individual negative powers from the other terms have to cancel, since $\bar B_j^2$ has nonnegative powers and constant coefficient at order zero. The complex scalar obstruction contradicts a nonconstant $\bar\theta_j$. No nonzero exponent occurs.

It remains to check polynomial solutions in slow time. Suppose $n$ is the first order at which some one of $\theta_i,P_i,B_i,C_i$ varies in $\tau$. Stationary lower angles give $B_i=0$ through lower orders, and lower $P_i$ are constant. The second equation of (10) at $d_1+n$ gives $[u^n]B_1=0$ because all lower velocity orders vanish. Thus the corresponding angle coefficient is constant. For $i>1$ put $T_i=[u^n]\theta_i$. From (9),
$$
       \ddot T_i=-3a_1 g'(\theta_i^0-\theta_1^0) T_i+\text{constant}.
$$
At $\pi$ the derivative $g'$ is $-7/8$, and at the other two angles it is $9/4$. Each is nonzero, so the polynomial $T_i$ is constant. Then all the coefficients of $B_i$ at this order vanish and $P_i,C_i$ have constant coefficients by the first two relations in (9), a contradiction.

All slow-time position coefficients are stationary. Injectivity of the time substitution and analyticity in the original variables give exact stationarity in the rotating frame on the selected arc. This contradicts selection for the rigidity assertion and completes the proof.

## Limitations

The order inequalities are strict. When two subsequent satellites have the same mass order, more than one scalar slow energy can enter the first unknown coefficient. The argument does not separate such a sum. Simultaneous collapse of some of the distance ratios is also excluded by the hypothesis. The mass threshold remains qualitative.
