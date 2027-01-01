# A uniform potential bound at a transverse collinear instant

**Theorem proposed for review.** Consider $N\ge2$ Newtonian bodies of positive masses in three dimensions. Suppose scalar inertia about the barycenter is constant on a collision-free time interval of positive duration. At one instant let the bodies be collinear and the centered velocities perpendicular to their line. Use units of total mass, root-mean-square radius and Newtonian time, so $G=M=I=1$. Order the labels along the line. Write
$$
 w_{ij}=m_i m_j,\qquad W=\sum_{i<j}w_{ij},\quad a=m_1m_N,\quad
 U=\sum_{i<j}w_{ij}/r_{ij},\qquad C=|L|,\quad \Delta=U-C^2 .
$$
Here $L$ is angular momentum in the barycentric frame. In arbitrary units the normalized potential is $U_{\rm phys}\sqrt{I_{\rm phys}}/(G M^{5/2})$, and $C^2/U$ is the fraction $|L_{\rm phys}|^2/(2T_{\rm phys} I_{\rm phys})$ of the angular momentum bound.

Define
$$
 \begin{aligned}
 B&=\min\left\{\frac{W-a}{e^2 a},\,
                    \left(1+\tfrac12\log(W/a)\right)^2\right\},\qquad
 \lambda=28a^{5/2},\\
 E^2&=\frac{1}{\sqrt a}
       \left(\sum_{i<j}w_{ij}(j-i)\right)
       \left(\sum_{i<j}\frac{w_{ij}}{j-i}\right).
 \end{aligned}
$$
Then
$$
       \boxed{\quad C^2\ge \frac{U}{1+B},\qquad
             U\le E^2(1+4B)^2 .\quad}                              \tag{1}
$$
If the orbit is nonrigid, the first bound strengthens to
$$
                   C^2\ge\frac{U+\lambda B}{1+B} .                 \tag{2}
$$
These bounds hold with the given ordering for the whole orbit. In particular, for a compact set of positive mass fractions all such real orbits at unit inertia lie in one compact set of phase space away from collisions. At the instant of collinearity the velocities also satisfy one strict sign rule on every cut in the ordering. At each fixed mass vector there is also a forbidden interval for nonrigid crossings immediately above the minimum potential in the given collinear ordering. No simplicity or nonresonance of the collinear spectrum is required.

The proof constructs two bounded auxiliary functions **on the imaginary-time continuation**. One has strictly positive derivative if the angular momentum is too small. The other has strictly positive derivative if the potential is too large. These restrictions are uniform in the orbit. The case of nonrigid trajectories in the remaining compact region is open here.

## 1. Motion in imaginary time

Set the transverse instant to zero, continuing analytically through an endpoint if necessary. The [imaginary-time rank argument](reversal.md) applies because reflection in the line reverses the velocities. It places the real motion in a fixed plane. In the complex continuation to time $\mathrm i s$ write the planar coordinates as $x_i(s),\mathrm i y_i(s)$ with $x_i,y_i$ real. The real virial identity $I''=4T-2U=0$ and conservation of $T-U$ give $U=2T$ constant. In the real plane orient the quarter turn $J_0$ to agree with the angular momentum when it is nonzero. With $z_i$ denoting the centered real positions, $\Delta=\sum_i m_i|\dot z_i-CJ_0z_i|^2$ by $I=1$. Thus $\Delta\ge0$ and vanishing forces one rigid rotation on the whole interval. A nonrigid trajectory has $\Delta>0$.

Let $p=x+y,\ q=x-y$ and use primes for differentiation in $s$. Write $p_e=p_j-p_i$, $q_e=q_j-q_i$ for $e=ij$, $i<j$. Here $q$ denotes a scalar list.

The quantities
$$
  r_e=\sqrt{p_e q_e},\qquad
  \theta_e=\tfrac12\log(p_e/q_e),\qquad
  W_e=\tfrac12(p_e' q_e-p_e q_e')=r_e^2\theta_e'
$$
are defined on the whole real $s$-axis. Indeed along the solution
$$
  p_i''=\sum_{j\ne i} m_j(p_i-p_j)/r_{ij}^3,\qquad
  q_i''=\sum_{j\ne i} m_j(q_i-q_j)/r_{ij}^3 .                       \tag{3}
$$
The products $p_e q_e$ start positive, and $\sum w_e r_e^2=1,\ \sum w_e/r_e=U$ by continuation of the two conserved levels. Hence on the initially positive branch every $r_e$ stays between $w_e/U$ and $1/\sqrt{w_e}$. No coordinate or velocity can blow up in finite time by (3) with these bounded coefficients. All $p_e,q_e$ therefore remain strictly positive. Here we use bounds depending on $U$ to justify identities on a single orbit. We will eliminate this dependence from the compactness assertion.

Let $P=p_N-p_1,\ Q=q_N-q_1,\ d=r_{1N}=\sqrt{P Q},\ \theta_*=\theta_{1N}$. Each positive gap is at most its list's full span, so
$$
   1/\sqrt W\le d\le1/\sqrt a,\qquad
          |\theta_e-\theta_*|\le\log(d/r_e).
$$
The first inequality uses $\sum w_e r_e^2=1$ and $r_e\le d$. Define the weighted mean and variance
$$
       \bar\theta=\sum_e w_e r_e^2\theta_e,\qquad
       V=\sum_e w_e r_e^2(\theta_e-\bar\theta)^2 .
$$
Then $V\le B$. Indeed the variance is at most the squared deviation from $\theta_*$, and $r\log(d/r)\le d/\exp(1)$ for $0<r\le d$, with zero contribution from the longest edge. Alternatively bound $\log(d/r)$ by $1+\log(d/r)$. The function $x\mapsto x(1+\log(d/\sqrt x))^2$ is concave on $0<x\le d^2$, as seen by two differentiations. Jensen with the weights $w_e/W$ gives the second bound in $B$. Also $|\theta_*-\bar\theta|\le\sqrt B$.

We record a boundedness fact. Both $P$ and $Q$ are positive convex functions on the whole line with $P''\le kP$, $Q''\le kQ$ for a finite constant $k$ by the endpoint equations. Thus $|P'|\le\sqrt k P$, and likewise for $Q$. For instance if $P'<-\sqrt k P$ at some point, comparison forward with $z''=kz$ would force $P$ to vanish. The other inequality uses reversed time. All $|p_e''|$ are bounded by a constant times $P$ by (3), and $P$ is comparable to its value at a given point throughout the next unit interval. A unit-time difference with Taylor remainder therefore gives $|p_e'|=O(P)$. Similarly $|q_e'|=O(Q)$. All $W_e$ are bounded, since $P Q=d^2$ is bounded.

## 2. The positive contribution of each triple

The weighted sum $\sum_e w_e W_e$ is constant by symmetry of (3) in the mass metric. Its absolute value is the physical angular momentum magnitude at zero. Choose the sign of $y$ so it is $C\ge0$. Write $K=\sum w_e (r_e')^2$. The continuation of twice the inertial kinetic energy gives
$$
       \sum_e w_e r_e^2(\theta_e')^2=U+K .
$$
Indeed the bilinear velocity square at $\mathrm i s$ is the negative of the $s$-derivative square, giving $-\sum_e w_e p_e'q_e'=U$. Thus with $F=\sum w_e W_e\theta_e$ we have
$$
             F'=U+K+\Phi,\qquad \Phi=\sum_e w_e W_e'\theta_e .
$$
We prove
$$
                         \Phi\ge 28d^{-5}V\ge\lambda V .          \tag{4}
$$
For $N=2$ both sides are zero.

In a triple $i<j<k$ use the edge names $u=ij,\ v=jk,\ l=ik$ and let $\kappa_e=r_e^{-3}$. When the derivatives in (3) are grouped by triples, the contribution of this triple to $\Phi$ is
$$
  m_i m_j m_k Z
 \left[(\kappa_v-\kappa_l)(\theta_u-\theta_l)+
       (\kappa_u-\kappa_l)(\theta_l-\theta_v)\right],
 \quad Z=\frac{p_u q_v-p_v q_u}{2}=r_u r_v\sinh(\theta_u-\theta_v).
$$
The two gaps add to the longest one. Consequently $r_l\ge r_u+r_v$ and $\theta_l$ is between the other two values. The contribution is nonnegative. We show that it is at least $28m_i m_j m_k Z^2/r_l^5$.

For $Z\ne0$ put $A=r_u/r_l,\ D=r_v/r_l$, so $A,D>0$ and $A+D\le1$. Put $h=\theta_u-\theta_l,\ j_*=\theta_l-\theta_v$. The gap identities give
$$
 \begin{aligned}
 Z&=r_u r_l\sinh h=r_l r_v\sinh j_*,\\
 2A\cosh h&=1+A^2-D^2,\qquad 2D\cosh j_*=1+D^2-A^2 .
 \end{aligned}
$$
After division by $m_i m_j m_k Z^2/r_l^5$, the contribution is
$$
 \begin{aligned}
 \frac{D^{-3}-1}{A}\frac{h}{\sinh h}
  +\frac{A^{-3}-1}{D}\frac{j_*}{\sinh j_*}
 &\ge \frac{2(D^{-3}-1)}{1+A^2-D^2}
            +\frac{2(A^{-3}-1)}{1+D^2-A^2}\\
 &\ge \left(\sqrt{D^{-3}-1}+\sqrt{A^{-3}-1}\right)^2\ge28 .
 \end{aligned}
$$
The first step uses $x\coth x\ge1$, the next Cauchy–Schwarz. For the last step, if one argument is below $1/4$ its term alone suffices. Otherwise both lie in $[1/4,3/4]$. The function $x\mapsto\sqrt{x^{-3}-1}$ is decreasing and convex there, since its second derivative has the sign of $5-8x^3$. Apply Jensen and $(A+D)/2\le1/2$. The case $Z=0$ is immediate.

The following weighted area identity accounts for all triples.
$$
 \sum_{i<j<k} m_i m_j m_k Z_{ijk}^2
     =\sum_{e<f} w_e w_f r_e^2 r_f^2\sinh^2(\theta_e-\theta_f)
     \ge V .
$$
Both sides of the equality are one quarter the determinant of the two-by-two mass Gram matrix of $p,q$. For the left identity adjoin the constant row of ones, orthogonal to $p,q$ and of mass norm one. Expand the determinant by Cauchy–Binet. For the right identity express each Gram entry as a sum over edges by centering, and expand again. The inequality uses $|\sinh x|\ge |x|$ and the pair formula for variance. This proves (4).

## 3. A bounded function testing angular momentum

Although $F$ is unbounded, $H=F-C\bar\theta$ is bounded. Indeed each $W_e$ and each difference $\theta_e-\bar\theta$ is bounded. Put
$$
              R=\sum_e w_e r_e r_e'(\theta_e-\bar\theta).
$$
Differentiating the mean and using the constant inertia gives
$$
       \bar\theta'=C+2R,\qquad R^2\le K V,\qquad
       H'=\Delta+K+\Phi-2C R .                                    \tag{5}
$$
In particular $H'\ge\Delta+(\lambda-C^2)V$ by completing a square. Since $V\le B$, boundedness of $H$ implies
$$
                  \Delta\le \max(0,C^2-\lambda) B .
$$
Otherwise $H'$ would be uniformly strictly positive on the entire axis. This proves the angular momentum bounds in (1) and (2), and gives $C>0$ since $U>0$.

## 4. A second bounded function testing concentration

The angular estimate alone would permit an arbitrarily large $U$. To see a second restriction, take any fixed strictly increasing list $b_i$ and set $b_e=b_j-b_i$ for $e=ij$. Use
$$
 \begin{aligned}
 Z_+&=\sum_i m_i b_i p_i=\sum_e w_e b_e p_e,\qquad
 Z_-=\sum_i m_i b_i q_i=\sum_e w_e b_e q_e,\\
 B_1&=\sum_e w_e b_e,\qquad B_2=\sum_e w_e/b_e,\qquad
 E_b^2=B_1 B_2/\sqrt a .
 \end{aligned}
$$
The edge expressions use centering and $M=1$. In particular $Z_+$ is between $a b_{1N}P$ and $B_1 P$, and $Z_-$ has the same bounds with $Q$. By (3),
$$
       Z_+''=\sum_e w_e b_e p_e/r_e^3,\qquad
       Z_-''=\sum_e w_e b_e q_e/r_e^3 .
$$
Two Cauchy–Schwarz inequalities give
$$
 \sqrt{Z_+''Z_-''}\ \ge\ \sum_e w_e b_e/r_e^2\ \ge\ U^2/B_2,\qquad
 \sqrt{Z_+Z_-}\ \le\ B_1/\sqrt a .                                \tag{6}
$$
This uses every pair force with positive weight even when some bodies nearly coincide.

The positive convex functions $Z_+,Z_-$ have derivatives of opposite signs. Indeed $F'\ge U$ and $F-C\theta_*$ is bounded. Thus $\theta_*\to+\infty$ as $s\to+\infty$ and $\theta_*\to-\infty$ as $s\to-\infty$. Since $P=d e^{\theta_*}$ and $Q=d e^{-\theta_*}$, the function $Z_+$ tends to zero at negative infinity and $Z_-$ at positive infinity. Strict convexity gives $Z_+'>0>Z_-'$. Moreover their absolute logarithmic derivatives are bounded above and bounded away from zero. The upper bound follows from the gap derivative estimates of Section 1. For the lower bound each $Z$ satisfies $Z''\ge a^{3/2} Z$, since $r_e\le1/\sqrt a$. In the increasing case integrate after multiplying by $2Z'$ from negative infinity, where both $Z$ and $Z'$ tend to zero by convexity and the zero limit. This gives $(Z')^2\ge a^{3/2} Z^2$. Reverse time in the decreasing case.

Consider the logarithmic quantity
$$
     X=\tfrac14\log\frac{Z_+ Z_+'}{Z_-(-Z_-')} .
$$
By comparability just proved, $X-\theta_*$ is bounded. The four positive terms in its derivative have a simple product. The arithmetic-geometric mean inequality and (6) give
$$
 \begin{aligned}
 X'&=\tfrac14\left(\frac{Z_+'}{Z_+}+\frac{Z_+''}{Z_+'}
                   +\frac{-Z_-'}{Z_-}+\frac{Z_-''}{-Z_-'}\right)\\
   &\ge\left(\frac{Z_+'' Z_-''}{Z_+ Z_-}\right)^{1/4}
     \ge U/E_b .
 \end{aligned}                                                       \tag{7}
$$
Now $J=X-\bar\theta+H/C$ is bounded. By (5) and (7),
$$
 \begin{aligned}
 J'&\ge U/E_b-C+\Delta/C+\Phi/C+K/C-4R\\
    &\ge U/E_b-C+\Delta/C+\Phi/C-4C V\\
    &\ge U/E_b-C(1+4B).
 \end{aligned}
$$
The second inequality follows by completing the square in $\sqrt K$. A positive last line is impossible. Since $C^2\le U$, we obtain $U\le E_b^2(1+4B)^2$. Taking $b_i=i$ proves (1).

In fact the proof allows $E_b$ from **any** increasing list. With this choice the slightly stronger joint restriction is
$$
           U/E_b+\Delta/C\ \le\
                 C+\max(0,4C-\lambda/C)\,B .                       \tag{8}
$$
It follows by keeping (4) in the second line of the estimate for $J'$. When $N=2$ we have $B=0$ and $U=E_b^2=(m_1m_2)^{3/2}$ exactly.

### Velocities at the crossing

There is an additional test requiring only the data in the plane at the crossing. Use the transverse direction giving positive angular momentum. For every cut $1\le k<N$ the scalar initial coordinates $x_i$ along the line and the transverse velocities $v_i$ satisfy
$$
         \sum_{i>k}m_i v_i\ge a^{3/4}\sum_{i>k}m_i x_i>0 .          \tag{9}
$$
Indeed the proof with $Z_+$ works also with the nondecreasing step list $b_i=1$ for $i>k$, zero otherwise, whenever only the absolute logarithmic derivative estimate is used. The endpoint gap has coefficient $a>0$. At zero we have $p_i=x_i,\ p_i'=v_i$. Since $\sum m_i v_i=0$, the center of mass of the right block at this crossing moves transversely faster than that of the left block in the chosen direction. The test orders the means of complementary blocks. It does not order all individual velocities.

In real time $r_{ij}\ge m_i m_j/U$, $m_i |q_i|^2\le1$ and $m_i|\dot q_i|^2\le U$ in centered physical coordinates. Analyticity propagates the scalar identities on the maximal real interval. The state bounds and positive separation give continuation for all real time. Thus (1) gives the asserted uniform compactness, even though the constants used to prove boundedness of $H,J$ depended on the individual orbit.

## 5. A gap above the collinear minimum without a spectral test

Fix a positive mass vector and the ordering. The unique ordered collinear minimum of $U$ at $I=1$ is the normalized collinear central configuration. For instance minimize $I/2+U$ on the ordered centered line by strict convexity, then rescale. Along any shape ray minimizing in the scale gives a value proportional to $(U\sqrt I)^{2/3}$. Write $U_*$ for the minimum at $I=1$. Then there is an $\epsilon>0$ such that a transverse collinear instant with constant inertia and $U<U_*+\epsilon$ forces relative equilibrium. The size of the gap can be chosen uniformly on compact subsets of the positive mass fractions.

At the minimum let $X$ be the centered scalar list of coordinates. The symmetric operator in the mass metric
$$
       (A v)_i=\sum_{j\ne i}m_j (v_i-v_j)/|X_i-X_j|^3
$$
has smallest eigenvalue $U_*$ on centered lists, with simple eigenvector $X$. To see this, pass modulo translations to consecutive gaps. Every off-diagonal entry of the induced matrix is strictly negative, by subtraction of the two inverse cubes on the same side of a gap. Its positive eigenvector is the list of gaps of $X$ with eigenvalue $U_*$ by the central equations. For any independent real eigenvector, scale it to lie componentwise below the positive vector with equality in one coordinate. At that coordinate strict negativity off the diagonal forces its eigenvalue to be larger. The [collinear spectral argument](collinear-local.md) gives the matrix entries.

Suppose a sequence of nonrigid transverse instants tends to the minimum level, allowing masses to converge within the positive orthant. After centering and rotation, the positions converge to the corresponding limiting $X$ by compactness, uniqueness and continuity of the minimum. The velocities have a converging subsequence and the limiting state is transverse. At that instant twice differentiating $U$ in real time gives
$$
        0=U_*^2-\sum_{j=1}^2\langle v_j,A v_j\rangle_m,\qquad
                  \sum_{j=1}^2\|v_j\|_m^2=U_* ,
$$
where $v_1,v_2$ denote the lists of the two transverse components. Indeed the acceleration is $-U_* X$ and the transverse Hessian is $-A$. Equality forces every transverse list to be a multiple of $X$. Thus the limiting data are those of a relative equilibrium.

Rotate each motion so that the line is the first axis and its nonzero angular momentum is along the third. By the rank result the whole motion lies in the horizontal plane. Work in units with $|L|/I=1$ for each orbit, using length scale $(|L|/I)^{-2/3}$ and time scale $(|L|/I)^{-1}$ in the previous units. These have finite positive limits. Use a frame rotating with angular speed one, writing $z$ for the list of planar positions, $D$ for real-time differentiation in the new units and $J_0$ for a quarter turn. The limiting positions are a stationary list $X_0$ on the first axis. The operator $A_0$ at this scale has smallest centered eigenvalue one.

Put $\sigma^2=\sum m_i |Dz_i|^2$ and $(u,w)=Dz/\sigma$ componentwise. The number $\sigma^2$ is constant, positive and tends to zero by convergence to the relative equilibrium. Indeed it is twice inertial kinetic energy minus $|L|^2/I$ in the new units. The normalized velocities have mass norm one. Differentiating the rotating equations gives
$$
       D^2(Dz/\sigma)+2J_0D(Dz/\sigma)=H(z)(Dz/\sigma)
$$
where $H$ is the derivative of the rotating static force, including the centrifugal term. The positions tend uniformly to the stationary limit on each bounded interval. The first derivatives of the normalized velocities are bounded on compact intervals since multiplication by $\exp(tJ_0)$ gives a function with bounded norm and bounded second derivative there. Pass to a subsequence in $C^1$ on compact intervals. The limiting solution exists for all real times and satisfies
$$
  D^2u-2Dw=(1+2A_0)u,\qquad D^2w+2Du=(1-A_0)w,\qquad
              \|u\|_m^2+\|w\|_m^2=1.
$$
The component lists are centered and orthogonal to $X_0$ by differentiation of inertia and the axial angular momentum identity $\sum m_i\langle J_0 z_i,Dz_i\rangle=0$. Crucially, transversality gives $u(0)=0$.

On any mass-orthonormal eigenline with eigenvalue $\alpha>1$ the characteristic polynomial is $s^4+(2-\alpha)s^2+(1+2\alpha)(1-\alpha)$. There is a real pair of roots, excluded by global boundedness, and an imaginary pair $\pm\mathrm i\omega$ with $\omega>0$. Thus for a real amplitude $b$ the components on this line are
$$
    u=b\sin(\omega t),\qquad
    w=b\gamma\cos(\omega t),\qquad
    \gamma=(\omega^2+1+2\alpha)/(2\omega)>1 .
$$
Every nonzero mode strictly decreases its squared norm from time zero to all sufficiently small nonzero times. Orthogonality makes the changes add even at a multiple frequency. This contradicts the constant unit norm. The argument along any convergent mass subsequence proves the uniform assertion.

## What the restrictions leave

The two bounded functions use the ordered positive gaps in imaginary time. They are not defined by this argument at a general real configuration. At a transverse collinear instant the estimates leave a compact set of possible nonrigid data away from collinear rotation. If all labeled squared distances are even about an instant, the [rank test](reversal.md) shows that only this transverse case needs to be considered for a nonrigid orbit.

## Checking the inequalities

The [rational test](check_transverse.py) covers 33 ordered pairs of lists with 2 through 12 bodies. It derives each acceleration from (3), compares every coefficient of the $\theta_e$ in $\Phi$ to the triple expansion, and tests the area and projection identities with exact fractions. These artificial lists need not be trajectories. The tests use $p_i=s_i^2,\ q_i=-s_i^{-2}$ before centering, so every gap product has a rational square root at rational positive $s_i$.

For the rational factor used in (4) there is also a certificate without square roots. Put $x=A,\ y=D,\ s=x+y,\ h=x-y$. The polynomial identity
$$
 \begin{aligned}
 &4[x^3(1+y^2-x^2)+y^3(1+x^2-y^2)-16x^3y^3]\\
 &\quad=(s^3+3s h^2)(1-s^2)
        +(s^2-h^2)\big(s^3(1-s)+s h^2+h^2(2s^2-h^2)\big)
 \end{aligned}
$$
has nonnegative right side. Clearing the remaining denominators uses $(1+x^2-y^2)(1+y^2-x^2)\le1$. At $x=y=1/2$ equality holds in the rational factor. Already $x=y=999999/2000000$ makes it strictly less than $28.001$. Taking equal neighboring lengths with a rapidity difference tending to zero shows that the original single-triple factor tends to 28 as well. The global constants in (1) need not be optimal.

The [Lean file](../lean/Saari/Transverse.lean) verifies the rational factor, the logarithmic derivative calculation and the scalar deductions of (1), (2) and (8). Its hypotheses include the scalar bounds, derivative identities, signs of the projections, estimate (6) in product form and the two specific bounded differences. The geometric construction of these inputs, imaginary-time continuation and local spectral argument remain in the paper.
