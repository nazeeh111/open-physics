# Constant inertia in space | Research note

> Can gravity change the shape of a system without changing its overall spread? The scalar moment of inertia counts a single weighted sum of squared distances. It can stay extraordinarily close to constant while individual distances change.

!trajectory

! Three views of the same four masses at equal time intervals. The orange edge shortens by about 12 percent. The green curves trace the paths in a frame moving with the center of mass, marked by a cross. The view is orthographic and uses a fixed scale.

!charts

**The first change appears at order twenty.** We give two spatial solutions in which the first nineteen derivatives of inertia vanish at one instant. In the example above the change is less than three quadrillionths at time one. We certify a strict increase throughout the positive time interval shown. A finite string of zeros does not establish constancy.

**For four bodies.** We propose a proof of Saari’s conjecture for four arbitrary positive masses in space. Pages 17–22 trace the argument from six distances to a count of zeros and poles. The full proof is in the companion manuscript. Its algebraic steps merit independent review.

**For any number of bodies.** We give a polynomial test for changing inertia, rigidity for two fixed real label patterns and restrictions on clustering. The unrestricted problem remains open here for five or more bodies.

! Open Physics · Research draft · December 2026 · Guide to the proof and its verification

---

# What a fixed spread forces | 01   /   Mechanics

Write $q_i$ for positions relative to the center of mass, $v_i$ for their velocities, $m_i>0$ for the masses and $r_{ij}=|q_i-q_j|$. The full center moves at constant velocity by pairwise force cancellation. We assume $N\geq2$, $G>0$ and $r_{ij}>0$ on an interval with nonempty interior. Define $M$ as the total mass. With the positive convention for the gravitational potential, Newton’s equations are

$$ q_i''=-G\sum_{j\ne i}m_j\frac{q_i-q_j}{r_{ij}^3},\qquad U=G\sum_{i<j}\frac{m_i m_j}{r_{ij}}. $$

Let $K$ denote twice the kinetic energy. Expansion of squares and the vanishing mass sum of the centered positions give

$$ I=\sum_i m_i|q_i|^2=\frac{1}{M}\sum_{i<j}m_i m_j r_{ij}^2,\qquad K=\sum_i m_i|v_i|^2. $$

## The two constants

Differentiate $U$ edge by edge. Grouping the two terms of every pair in the derivative of $K/2$ gives precisely the same result. Thus $E=K/2-U$ is constant. In the derivative of the mass pairing of position and velocity, each unordered pair contributes $-Gm_i m_j/r_{ij}$ to the acceleration term. Hence

$$ \frac{I''}{2}=K-U,\qquad I\ \mathrm{constant}\quad\Longrightarrow\quad K=U=-2E>0. $$

## A compact, collision-free phase space for each orbit

All three bounds below are uniform along the given orbit. The distance bound uses the positivity of each term of the potential.

$$ |q_i|\leq\sqrt{I/m_i},\qquad |v_i|\leq\sqrt{U/m_i},\qquad r_{ij}\geq Gm_i m_j/U. $$

The Newtonian vector field is real analytic away from collisions. Constancy on the given interval propagates to the maximal orbit by the identity theorem. The bounds keep this orbit in a compact subset of the regular phase space, so continuation gives all real times. Its closure is compact, collision-free and invariant by continuous dependence. The bounds do not keep different solutions away from collision by one common distance as masses or energy vary.

! Lean verifies the interval identities, all three bounds, and compactness and separation on the closure. The extension in time here uses the usual analytic ordinary differential equation theorem.

---

# From one scalar to all distances | 02   /   Rigidity

> A relative equilibrium has one constant vector $\omega$ with $v_i=\omega\times q_i$ for every body and time. The implication from fixed mutual distances to this conclusion has no rank assumption.

## Why fixed distances suffice

Use the mass inner product on centered label lists. For fixed distances the equation along the orbit is $q''=-Aq$ with a fixed self-adjoint positive matrix on these lists. Its quadratic form on a scalar list $a$ is

$$ \langle a,Aa\rangle_m=G\sum_{i<j}m_i m_j(a_i-a_j)^2/r_{ij}^3. $$

The only zero vectors of the form before centering are constant lists. In a mass-orthonormal eigenbasis, each spatial column $x_j$ satisfies $x_j''=-\lambda_j x_j$ with $\lambda_j>0$. All scalar products of the columns are fixed, by distance polarization and centering. Each nonzero column is therefore a circle, with initial position and velocity orthogonal and the speed equal to $\sqrt{\lambda_j}$ times its radius.

If two active frequencies differ, product-to-sum identities and independence of the sum and difference frequencies force their two rotation planes to be orthogonal. That requires four physical dimensions. At the same frequency write the columns as $a_j\cos t+b_j\sin t$ in the rescaled time. Constancy of all products gives

$$ a_j\cdot a_k=b_j\cdot b_k,\qquad a_j\cdot b_k=-b_j\cdot a_k. $$

On their joint span the rule $a_j\mapsto b_j$, $b_j\mapsto-a_j$ preserves the full Gram matrix, so is well defined and isometric. Its square is minus the identity. The span is even-dimensional, hence a plane in space. Undoing the time scale gives a single uniform rotation. This proves the fixed-distance implication, also obtained by Gram identities in the Lean library.

## When two level equations are enough

Two fixed weighted sums do not by themselves fix all the distances. Squared distances in an affine line are an exception. The function $s\mapsto s^{-1/2}$ is strictly convex for $s>0$, so the potential is strictly convex on any nontrivial line of positive squared distances. A level contains at most two points on that line. Continuity leaves a single point. This also applies in any affine two-plane cut transversely by the inertia equation.

---

# A test for invariant trajectories | 03   /   Recurrence

Angular momentum $L=\sum_i m_i q_i\times v_i$ is conserved because pair forces are central. With $\omega=L/I$ the following is an exact sum of squares.

$$ D=IK-|L|^2=I\sum_i m_i\left(|v_i-\omega\times q_i|^2+(\omega\cdot q_i)^2\right). $$

A vanishing deficit gives a relative equilibrium. Conversely, project a uniform rotation onto its axis. Every axial acceleration vanishes. The quadratic form on page 3 forces all axial positions to agree, hence to vanish after centering. This gives $L=I\omega$ and $D=0$. Every nonrigid constant-inertia orbit therefore has **constant positive deficit**. Its compact closure contains no relative equilibrium. A minimal nonempty compact invariant subset yields a recurrent counterexample with the same deficit, if any counterexample exists.

## A constructive equivalence on a fixed level

Fix the masses and positive values of $I=I_0$, $K=U=K_0$ and $D=D_0$. Retain centered states and set $s_{ij}=1/r_{ij}>0$. The resulting set $S$ is compact by page 2. Differentiation $X$ along the lifted flow is polynomial because

$$ s_{ij}'=-s_{ij}^3(q_i-q_j)\cdot(v_i-v_j). $$

Let $f_0=I-I_0$ and $f_{j+1}=Xf_j$. If no complete orbit stays in $S$, compactness and analyticity give a finite $n$ and $c>0$ with $\sum_{j=1}^n f_j^2\geq c$ there. Otherwise the nested zero sets would contain a state with every derivative zero. Its energy and page 2 would give a complete orbit in $S$.

Set $a_1=1$ and $a_j/a_{j-1}=\epsilon^{n+1-j}$ for $2\leq j\leq n$. With $B=\max_S |f_{n+1}|$, take $\sqrt{\epsilon}\leq1/4$ and $\epsilon B^2<c/2$. Then

$$ P=\sum_{j=1}^n a_j f_{j-1}f_j,\qquad XP\geq a_n(c/2-\epsilon B^2)>0\quad\mathrm{on}\ S. $$

Indeed $f_0=0$ there. The interior cross terms cost at most $\sqrt{\epsilon}\sum a_j f_j^2$ by $a_j^2=\epsilon a_{j-1}a_{j+1}$ and twice the product bound. The last costs at most $a_{n-1} f_{n-1}^2/4+\epsilon a_nB^2$ for $n\geq2$. For $n=1$ the derivative is $f_1^2$. Conversely a strictly positive derivative contradicts boundedness on any complete orbit in $S$. The missing input is exclusion of common zeros on every positive-deficit level.

---

# A tetrahedron cannot stay nearly regular | 04   /   Four bodies

> **Shell theorem.** Normalize $M=G=1$. Put $h=1237/1000$ and $\omega^2=(1+h^{-2})/(1+h)$. On any closed interval of duration $\pi/\omega$ some pair leaves the closed interval $[1,h]$. No inertia hypothesis is needed.

For other physical units, multiply the two distance endpoints by a length $a>0$ and the time bound by $\sqrt{a^3/(GM)}$. The argument works at every positive mass ratio.

## A combination that cannot vanish

On the three-dimensional space $\sum_i c_i=0$, put $Yc=\sum_i c_i q_i$. Normalize a nonzero real list by $\sum |c_i|=2$. The sums of the positive and negative parts are each one. Set $T=\sum c_i^2\geq1$, $D_h=h^2$ and $x=\min_i |c_i|$.

$$ |Yc|^2=-\sum_{i<j} c_i c_j r_{ij}^2\ \geq\ 1-D_h+D_hT/2=B^2>0. $$

The opposite signs have total absolute product one. The like signs have total product $1-T/2$. This proves the bound even before using dynamics. In particular $Y$ is invertible throughout any such interval. A flattened configuration is already outside this shell.

## Comparison with a single oscillator

Use dimensionless time $\tau=\omega t$. With primes in this time, $F=Y''+Y$ and $\kappa=\omega^{-2}$, group forces by the attracting body. Since the list sums to zero,

$$ Fc=\sum_j m_j\sum_{i\ne j}c_i(1-\kappa/r_{ij}^3)(q_i-q_j). $$

The function $r-\kappa/r^2$ increases from $-E_h$ to $E_h$, where $E_h=(h^3-1)/(1+h^2)$. For the rays from any one body the cosine law gives pairwise cosines in $[0,q]$ with $q=1-1/(2h^2)$. Indeed $h^2<2$ gives positivity and the maximum occurs at adjacent sides $h,h$ and opposite side 1. To see monotonicity in an adjacent side, the derivative has the sign of its square plus the opposite square minus the other adjacent square.

---

# Why the oscillator forces escape | 05   /   Four bodies

Square each three-ray sum. Bound off-diagonal products by $q$ times the product of magnitudes and use the triangle inequality with $\sum m_i=1$. Discarding the smallest coefficient gives

$$ |Fc|^2\leq E_h^2\left((1-q)(T-x^2)+q(2-x)^2\right)=A^2. $$

The difference $B^2-A^2$ increases with $T$. Two signs on each side give $T\geq x^2+(1-x)^2+1/2$. A singleton sign gives $T\geq4/3$, which already suffices using $x=0$ in the upper bound. Zero coefficients cause no exception. In the two-and-two case define

$$ g(x)=B^2-A^2\quad\mathrm{at}\quad T=x^2+(1-x)^2+1/2. $$

This quadratic has positive leading coefficient and minimum greater than $3/5000$. One can verify it by forming $a=(g(1)+g(-1))/2-g(0)$ and $b=(g(1)-g(-1))/2$, then checking $4a(g(0)-3/5000)>b^2$. All constants here are rational. Thus $A<B$.

## The real eigenvector selects a time direction

At the midpoint $Y^{-1}Y'$ is a real endomorphism of odd dimension. Choose a real eigenvector and rescale it as above. Along it the unforced oscillator is $(\cos s+\lambda\sin s)Y(0)c$. It vanishes at some signed $s$ with $|s|\leq\pi/2$. By integrating the forced oscillator from zero,

$$ Y(s)c=\int_0^s\sin(s-u)F(u)c\,du,\qquad |Y(s)c|\leq(1-\cos s)A\leq A. $$

This contradicts $|Y(s)c|\geq B$. Lean uses an equivalent determinant test and differentiates the sine-kernel expression after taking its scalar product with the endpoint. This also handles a zero exactly at either end.

## A limit of this estimate

At $h=1.238$ the minimum of the same quadratic becomes negative. This failure concerns the bound. A different argument still rules out confinement to $[1,1.28]$ over sufficiently long intervals.

---

# Longer observations and the shell | 06   /   Four bodies

> **Longer-time result.** The shell with $h=32/25$ cannot persist for $2^{17}/\omega$ in the same units, with $\omega$ recalculated at the wider endpoint. This duration is sufficient and has not been optimized.

This page explains the argument in the accompanying shell proof. It uses a spectral inequality and a bounded derivative in addition to exact arithmetic. Only the shorter-time theorem is formalized in Lean.

Define $H(t)$ to be the average of $Y(t-\pi/2)$ and $Y(t+\pi/2)$ in dimensionless time. The free oscillations cancel. The remainder is a positive cosine-weighted average of the residual $F$. The endpoint transition matrix has positive determinant. It has an odd number of positive eigenvalues with multiplicity. An eigenline for any such value gives the same direction at the two endpoints.

The shell estimates force two positive and two negative coefficients on that eigenline. Every positive eigenspace is one-dimensional, since two dimensions would allow a zero coefficient. Nonreal roots come in pairs, so the parity of the count for each partition is locally constant, even through eigenvalue collisions. At least one partition therefore persists. Label it $12$ against $34$ and put $c_0=(1,1,-1,-1)/2$.

## A lower bound competes with a frequency bound

Write $S$ for the sum of the deficits from $h^2$ of the two within-pair squares and the excesses over one of the four crossing squares. Let $V$ be its average at the two shifted times. Interpolation of the eigenvector with $c_0$ gives

$$ |Hc_0|^2>0.363^2+0.123 V. $$

The proof certifies this inequality by covering the two coefficient parameters with 3,724 closed rectangles. For the integrated upper bound, the shift acts at frequency $\xi$ by $\cos(\pi\xi/2)$. A quadratic majorant in $1-\xi^2$, a total derivative from the force equation and separate convexity give an upper density $0.131+0.123 S$ up to endpoint terms. The corner calculation checks 256 cases. After integration the small difference $0.363^2-0.131$ outweighs both end corrections. See the complete formulas and rational checker in the shell supplement.

---

# Two patterns, a moving physical plane | 07   /   Any body count

> **Theorem.** Let $q_i=a_i x+b_i y$ for fixed real coefficient lists and two moving spatial vectors $x,y$. Under constant inertia the motion is a relative equilibrium. There is no requirement that $x,y$ stay in one physical plane over time.

The theorem includes every centered three-body solution. It also applies to arbitrarily many labels constrained by two real patterns. A varying affine dependence between four bodies is outside its hypotheses. The proof uses the complex zero of an algebraic function. No actual collision in real or complex time is assumed.

## Projecting Newton’s equation

A persistently collinear orbit is rigid. Indeed write $q_i=s_i e$ for a unit line direction. Perpendicular acceleration gives $2s_i'e'+s_i(e''+|e'|^2e)=0$. Multiply by $m_i s_i$ and sum. Constant inertia kills the first term and forces the parenthesis to vanish. If the line turns, the $s_i$ are constant on an open interval and hence everywhere by analyticity. A fixed line is impossible, since the outermost body has a strictly inward acceleration bounded away from zero on the bounded complete orbit.

Otherwise work on an interval of rank two. Choose the lists centered and orthonormal for the mass inner product, set $G=1$ and let $X$ have columns $x,y$. Each coefficient difference is a scalar multiple of a real unit vector $p$. Combine parallel directions, assigning weight $w_p>0$ equal to the sum of $m_i m_j$ divided by each absolute multiplier. Projection gives

$$ B=X^{\mathsf{T}}X,\quad r_p^2=p^{\mathsf{T}}Bp,\quad U=\sum_p w_p/r_p,\quad X''=-X\sum_p w_p r_p^{-3}pp^{\mathsf{T}}. $$

Here $r_p$ is the length in the unit direction, before restoring its edge multiplier. The plane of symmetric matrices with trace $I$ has two coordinates. Distinct directions give affine linear polynomials with distinct zero lines. Their square classes are independent by orders on those lines. Adjoining the roots therefore gives a single irreducible cover. Its potential has a pole at a generic root zero, so fixing $U$ cuts the dimension to at most one. If any distance varies, the resulting field of functions on the orbit has transcendence degree exactly one.

---

# Giving the curve a clock | 08   /   Two patterns

We must also control velocities. In a frame obtained by triangular factorization, a rank-two position matrix is algebraic in its Gram entries. Express instantaneous velocities in that same frame. Every time derivative of $U$ is polynomial in the six velocity coordinates. Its part of the highest possible degree comes from moving on the straight line $X+sV$ with frozen velocity $V$. Using the acceleration even once lowers that degree.

## Why the velocity fiber is finite

At a real rank-two position suppose a complex $V$ annihilates every such leading form. Then the free-line potential is constant as an analytic germ. Continue the square roots to infinity on a ray avoiding the finitely many roots. Each term with nonconstant squared length tends to zero. Terms with constant squares keep their positive initial values. Positivity at the real point forces every squared length to be constant along the line.

The quadratic terms show that all velocity differences span a totally isotropic subspace of complex three-space, where the dot product is extended bilinearly. The dimension is at most one. If some velocity differs, the linear terms force every position difference between distinct velocity groups to be orthogonal to that null direction. Such differences span the position plane, by subtracting through another group. The normal line of a real plane contains no nonzero null vector. Thus $V=0$ by centering.

Projective compactness gives a finite selection of leading forms already excluding nonzero common roots. The bad coefficient locus is closed by projectivity. Hence the same exclusion holds at the generic point. Homogenizing the corresponding velocity equations gives a projective fiber missing the hyperplane at infinity, which must be finite. This adapts the free-line argument in the Illinois preprint. In particular the field generated by all scalar products among positions and velocities and by the signed lengths is a finite extension of the curve field. Newton’s equations make differentiation a derivation of this field.

## Where to look for a contradiction

On the smooth projective model a varying length has a zero. Potential constancy forces a second zero. Their directions $p,q$ cannot be orthogonal because the trace is positive. The two measured squares and trace now determine a finite $B$. Its quadratic form has at most two projective null lines. Exactly two lengths vanish. The next page rules out this event on the curve.

---

# Two vanishing lengths are incompatible | 09   /   Two patterns

Set $z=r_p$, $r=r_q$, $\rho=w_q/w_p$ and orient $d=p\cdot q>0$. The potential gives $r=-\rho z(1+O(z))$. Put $u=Xp$, $v=Xq$, $P=u^2=z^2$, $Q=v^2/\rho^2=z^2+O(z^3)$ and $K_*=u'\cdot v-u\cdot v'$. A vector square uses the bilinear dot product. Then

$$ C=u\cdot v=\frac{P+\rho^2 Q-(1-d^2)I}{2d}=C_0+O(z^2),\qquad C_0\ne0. $$

Write $f=z^{-3}$, $g=-\rho^3/r^3$, $a=w_p$, $b=w_q/\rho^3$, $\kappa=bd$. The relative equations are

$$ u''=-af u+\kappa g v+R,\qquad v''=bg v-ad f u+S. $$

Both remainders are linear in $u,v$ with coefficients constant up to $O(z^2)$. Let $\nu$ be the lowest fractional exponent of $z$ and set $\eta=\nu(z'/z)$. On a nonzero power differentiation shifts the exponent by $\eta$, since the derivation is $z'd/dz$. The identity

$$ K_*'=-(af+bg)C+\kappa g v^2+ad f u^2+R\cdot v-u\cdot S $$

has order $-3$. Thus $\eta=-3$ is impossible since the derivative of a constant vanishes. Below $-3$ the scalar $K_*$ is bounded. Above $-3$ it has order $-3-\eta$. Three differentiations of the squares, using $ad=\rho^2\kappa$, give

$$ P'''=2\kappa[g'C+g(2C'+K_*)]-2a(f'P+2fP')+R_1, $$

$$ Q'''=-2\kappa[f'C+f(2C'-K_*)]+2b(g'Q+2gQ')+S_1. $$

The two errors have order at least $\min(2+\eta,\nu K_*)$ by the product rule.

**Below −3**, the left side for $P$ has order $2+3\eta$, lower than the right side’s bound $\eta-3$. **Between −3 and −1**, subtract. The term $(f+g)'C$ has order $\eta-3$, below both $-5-\eta$ for the skew term and $3+3\eta$ for the left side. **At or above −1**, add. The term $(f+g)K_*$ has order $-6-\eta$, below $\eta-2$ for the derivative term and $2+3\eta$ on the left. In every case the lowest term cannot cancel. Thus all distances are fixed.

---

# One very tight binary | 10   /   Clusters

> **Theorem.** Fix $N\geq3$ and $G=M=I=1$. Keep the mass vector in a compact subset of the positive mass simplex. For every $d>0$ there is a $b>0$ such that if all but one separation are at least $d$ at any one instant of a constant-inertia orbit, the remaining separation is at least $b$.

The proof uses the rapidly revolving binary to measure many angular harmonics of the exterior gravitational field. The result does not give a numerical threshold and leaves multiple tight clusters possible.

## A common slow interval

Suppose to the contrary that $x=q_1-q_2$ has length $r$ tending to zero at time zero in a sequence of such orbits. Take convergent masses. Put $B=m_1+m_2$, $w=m_1m_2$, $\mu=w/B$. Let $Y$ collect the binary center $Q$ and the exterior positions with weights $B,m_3,\ldots,m_N$. Decompose

$$ I=I_Y+\mu r^2,\qquad U=w/r+W(Y,x). $$

Until any other separation falls to $d/2$, the exterior potential $W$ and its derivatives are uniformly bounded. So are $Y$ and $Y''$. As $U$ diverges along the sequence, $r$ is uniformly asymptotic to $w/U$. Hence $I_Y$ tends uniformly to one.

Initial speeds of $Y$ are bounded. Otherwise rescale to $s=Vt$ where the initial speed norm $V$ diverges. The initial rescaled speed is one and the rescaled acceleration is uniformly small. A fixed short interval in $s$ stays before exit since the exterior positions and binary center move by at most $|s|+O(s^2/V^2)$ and both inner bodies stay close to that center. Taking limits would give a nonconstant straight line on a positive definite ellipsoid.

The same exit estimate now gives a common original-time interval. There $Y$ converges along a subsequence in position and velocity to a Newtonian outer solution with the binary replaced by mass $B$ at its center and with inertia one. This follows from the uniform bounds and convergence of the exterior equations at $x=0$.

---

# A rapidly rotating frame | 11   /   Clusters

Fix any interior time $t_0$. Let $\varepsilon=r(t_0)$ and $\delta=\sqrt{\varepsilon}$. Since $K=U$, the relative speed is $O(\varepsilon^{-1/2})$. Centering the binary cancels the term of degree one in $x$ in $W$. Thus $\nabla_x W=O(\varepsilon)$ and

$$ \ddot{x}=-Bx/r^3+\mu^{-1}\nabla_x W,\qquad \dot W=O(1),\qquad \ddot W=O(\varepsilon^{-1}). $$

Differentiate $U=w/r+W$ twice. It gives $\dot r=O(\varepsilon^2)$ and $\ddot r=O(\varepsilon)$. The radial equation now gives transverse speed squared $B/r+O(\varepsilon^2)$. The binary angular momentum per unit reduced mass has length asymptotic to $\sqrt{B\varepsilon}$ and derivative $O(\varepsilon^2)$. Its limiting unit normal is constant across the slow interval.

## Separating the two time scales

At $t_0$ use the radial, tangential and normal directions as a fixed frame. Let $J$ be the generator of a unit-speed turn about the third axis, $R(\tau)=\exp(\tau J)$, $\tau=\sqrt{B}(t-t_0)/\delta^3$ and $x=\delta^2 Rz$. Write $P_k$ for the degree-$k$ term of $W/w$ in the binary displacement. In fast time,

$$ z''+2Jz'+J^2z=-z/|z|^3+\sum_{k\geq2}\delta^{2k+2}\nabla_z[P_k(Y,Rz)], $$

$$ Y''=\delta^6\mathcal{F}(Y,\delta^2 Rz)/B. $$

Here $\mathcal{F}$ is the ordinary exterior acceleration. The expression that must be constant is

$$ D=1/|z|+\delta^2 P_0(Y)+\sum_{k\geq2}\delta^{2k+2}P_k(Y,Rz)=\varepsilon U/w. $$

Initially $z=e_1$, $z'=\delta^5 a e_1+\delta^6 b e_2$ and $Y'=\delta^3 c$ for bounded $a,b,c$. Regard $\delta$ as a dummy variable while freezing these parameters, the actual masses and initial outer positions for each member of the sequence. The equations are analytic at $\delta=0$ and admit uniform finite Taylor expansions on a short fixed fast interval. Only the actual value of $\delta$ must give constant $D$.

---

# The exterior must fit on a line | 12   /   Clusters

Each coefficient in the expansion in $\delta$ is a finite sum of polynomials in $\tau$ times $e^{i\ell\tau}$. Call the greatest $|\ell|$ the bandwidth. For $z$, corrections begin at order 5 and have bandwidth at most $j/2-1$ at order $j$. For $Y$, order 3 is affine and every order $j\geq6$ has bandwidth at most $j/2-3$. Other positive orders below 6 vanish.

Indeed multiplication adds bandwidths at most. Each degree $k$ in the exterior force costs $2k+6$ powers of $\delta$ for at most $k$ harmonics. The inner perturbation costs $2k+2$ for at most $k$ harmonics. Substitution of a correction costs strictly more powers than twice the added bandwidth. Nonlinear internal terms need two corrections. The linearized inner equations for corrections $(X,L,Z)$ are

$$ X''-2L'-3X=F_1,\qquad L''+2X'=F_2,\qquad Z''+Z=F_3. $$

They introduce only frequencies zero and one in absolute value, allowing polynomial factors. This proves the bounds by induction, with bounded polynomial degrees at each order.

Let $p_k$ be the coefficient at frequency $k$ of $P_k(Y(0),Re_1)$. For $k\geq2$ the unique top-frequency forcing at order $2k+2$ has first components $k p_k,ik p_k$ by homogeneity and tangential differentiation. Hence $L'+2X$ has coefficient $p_k$, so $X$ has coefficient $(k+2)p_k/(1-k^2)$. In $D$ the coefficient is $(1+(k+2)/(k^2-1))p_k$. This frequency is absent at every lower order. On the common interval, coefficient extraction in the finite exponential-polynomial space is a bounded linear combination of evaluations. Apply it to constant $D$ and divide by $\delta^{2k+2}$. The uniform remainder forces $p_k\to0$.

For even $k=2l$, put $R_j=q_j-Q$ in a limiting frame. In the Newtonian expansion only the pure $k$th power of the linear term contributes at frequency $k$. Both binary weights add with positive sign. Thus

$$ \sum_{j=3}^{N}\frac{m_j}{|R_j|}\left(\frac{R_{j,1}-iR_{j,2}}{|R_j|^2}\right)^{2l}=0,\qquad 1\leq l\leq N-2. $$

Group equal nonzero squared bases. A Vandermonde matrix forces their positive grouped weights to vanish. Every exterior point is therefore on the fixed normal line, at every interior time. The limiting outer solution on this fixed line contradicts page 8.

---

# Why nineteen derivatives can vanish | 13   /   Certified dynamics

With $G=1$, prescribe masses $(1,1,p,q)$ and initial position and velocity lists before centering as follows.

$$ Q=((0,0,1),(0,0,-1),(a,0,0),(b,c,0)), $$

$$ V=((x,y,0),(-x,-y,0),(0,0,z),(0,0,w)). $$

Reflection across the horizontal plane and interchange of bodies one and two reverse the velocities and preserve the positions. Uniqueness makes inertia and potential even in time. In the increasing example the first three geometric parameters are about 3.213, 6.080 and 3.862. Its last two masses are about 0.874 and 7.405. The full data are defined by a root in the recorded box, not by these rounded values.

## Existence of the exact initial states

Let $U_j$ denote the coefficient of power $j$ in the local Taylor expansion of the potential. Since $I''=4E+2U$, the nine equations are $K(0)-U_0=0$ and $U_2=U_4=\cdots=U_{16}=0$. The six-pair series recurrence and its parameter derivatives enclose the resulting map $F$ and Jacobian. On each closed box of radius $10^{-60}$ about a stored center $c$, use the exact inverse $C$ of the midpoint Jacobian. Outward integer arithmetic verifies

$$ \|CF(c)\|_\infty<10^{-70},\qquad \|1-C\,DF\|_\infty<10^{-40}. $$

Thus $x\mapsto x-CF(x)$ is a contraction into that box. The unique root gives a nonzero tetrahedral volume and a shortening edge. Inertia is flat through degree 19. The degree-20 coefficient is $2U_{18}/380$, also checked directly from the pair distances. In the two boxes it is approximately $2.09701\times10^{-15}$ and $-6.55758\times10^{-12}$.

## Integrating past the initial instant

On each of 80 short steps the checker validates a tube by an acceleration bound and evaluates Taylor remainders over the whole tube. On the first step it factors out $t^{18}$ using the exact cancellations. On later steps it encloses $U(t)-U(0)$ directly. The result is strictly positive for $0<t\leq2$ in the first example. Therefore $I''$, $I'$ and $I-I(0)$ are all positive there.

---

# One polynomial for all mass ratios | 14   /   Any body count

> Can a bounded quantity rise strictly on every putative counterexample? The derivative would have to defeat a simple averaging obstruction. We can build one polynomial that locates the obstruction exactly.

Fix the number of bodies and an inertia target $I_0$. Adjoin inverse distances $u_{ij}$ to the positions and velocities. Their derivatives are $-u_{ij}^3(q_i-q_j)\cdot(v_i-v_j)$. Newton's equations are now polynomial. Keep the masses, gravity and target as variables with derivative zero. Write $X$ for differentiation by these equations.

Set $f_0=I-I_0$ and $f_{j+1}=Xf_j$. The ascending chain of ideals generated by successive $f_j$ stabilizes. Thus for some finite $n$ the vector $F=(f_0,\ldots,f_n)$ obeys $XF=B F$ for a polynomial matrix $B$. Put $E_F=\|F\|^2$. Linear uniqueness makes a single zero of $E_F$ equivalent to constancy throughout the trajectory.

## Completing the squares

We construct a polynomial $P$ whose derivative on the level $f_0=0$ is at least $E_F$ and vanishes precisely at $E_F=0$. For any polynomial $A$ build $P_{k,A}$, starting with $P_{0,A}=0$. Write $X(A f_{k+1})=b\cdot F$ and set

$$ P_{k+1,A}=A f_k f_{k+1}+P_{k,n+1+\|b\|^2/4}. $$

The only cross term is $f_k b\cdot F=\|F+f_k b/2\|^2-E_F-f_k^2\|b\|^2/4$. The product rule and induction give, on the level,

$$ X P_{k,A}=(n+1)\sum_{j<k}f_j^2+A f_k^2-k E_F+\mathrm{squares}. $$

The added squares vanish at $F=0$. Take $P=P_{n,n+1}$. The same construction works for any polynomial differential equation. The Lean development proves a version with a slightly larger coefficient in the recursion.

## The remaining physical implication

On the level, $XP>0$ precisely when inertia will differ somewhere on the orbit. In particular it vanishes on any hypothetical constant-inertia counterexample. The missing assertion for arbitrary body count is that $E_F=0$ forces angular deficit zero. It would make this very polynomial work at every state of positive deficit on the level.

---

# How many derivatives would suffice? | 15   /   Any body count

> The leading change can be invisible to nineteen derivatives. There is also a finite upper bound on the order at which a first change can appear. The gap is large even for four bodies.

The qualitative finite test on the preceding page is uniform in the positive masses. To get an explicit number, choose a pair of bodies as a ruler and a direction. Rescale distances by its length, velocities by the square root of that length, and choose a local time unit equal to the length to the power $3/2$. An orthonormal frame follows the chosen direction. A transverse position or velocity fixes the last rotation. This chart is regular even for collinear positions with a transverse velocity.

## One fewer coordinate

Use the normalized rate of change of inertia as one velocity coordinate $p$. Suppose the first change occurs at order $k\geq3$. Then $p$ vanishes to order $k-1$. Write the local equations as

$$ x'=f(x,p),\qquad p'=g(x,p). $$

Starting at the same $x$, solve the smaller system $x'=f(x,0)$. Integration shows that the resulting change in $x$ is of order at least $k$. Thus $g(x,0)$ along the smaller system has order exactly $k-2$. The slice $p=0$ need not be invariant. This comparison is the reason we can discard a variable before estimating multiplicity.

There are now $6N-11$ local coordinates. The additional $N(N-1)/2-1$ length coordinates describe a smooth graph. The contact note applies a local multiplicity formula and bounds the critical points of linear slices by multihomogeneous degree counts. With all motion confined to a line, the fourth derivative already excludes high contact. Taking the better of two ways of clearing the force denominators gives the sufficient cutoff

$$ H_4=13\,357\,140\,151\,848\,928\,207\,927\,358\,466 . $$

This number is an upper bound from an analytic argument and exact integer arithmetic. The Lean finiteness theorem does not need it. The two certified examples give the much smaller lower bound of 20 for a sufficient universal cutoff.

## An exact decision problem

For fixed $N$, require positive masses and inverse lengths, the defining distance equations, zero derivatives through the cutoff and positive angular deficit. A real solution would give a genuine counterexample. We have no feasible point of this kind. The four-body argument that follows takes a different route through complex geometry.

---

# Six distances and one real clock | 16   /   Four bodies

> Proposed theorem for review. For four arbitrary positive masses in three-dimensional space, constant scalar inertia on a collision-free interval of positive duration implies a single uniform rotation about the center of mass.

The next six sections explain the argument in the accompanying technical manuscript. They outline the reductions and give a way to inspect the difficult steps. The proof depends on long local calculations and exact polynomial computations that have yet to be formalized in Lean.

## A curve in time can fill a higher-dimensional algebraic set

Retain all polynomial equations with complex coefficients that are true of the six lengths throughout the real motion. Their common zero set is the Zariski closure. It is irreducible because products of nonzero analytic germs are nonzero. Its dimension $d$ counts algebraically independent functions of time. For example $t$ and $\exp(t)$ have just one clock but satisfy no polynomial relation.

Inertia fixes one weighted sum of the six squares. The potential fixes a second, independent level, a weighted sum of the reciprocals. Thus $d\leq4$. Squaring is a finite map, so signed lengths and their squares give the same dimension. Keeping the lengths themselves remembers which square roots occur in the forces.

## Why velocities cannot introduce arbitrary extra freedom

Work first at real rank at least two. In every time derivative of the potential the highest degree terms in velocity come from straight motion with the initial velocities. A common nonzero solution of all these leading equations would make the free-motion potential constant. Continue that germ to infinity, avoiding its finitely many branch points. Every nonconstant squared length contributes zero there. The constant lengths alone cannot supply the initial positive sum.

Consequently every free squared length would have to be fixed. Even for complex velocities, the differences of the velocities would then lie in a single null line perpendicular to the real position span. At rank at least two no such line exists in three dimensions. After removing translation, this excludes every direction at infinity in velocity space.

A finite group of these equations already suffices by projective compactness. This gives finitely many velocity choices at a general distance point in a frame built from the Gram matrix. We can therefore differentiate identities on a finite algebraic extension of the distance field. Persistent collinearity has its own direct proof.

---

# Vanishing lengths and escape to infinity | 17   /   Four bodies

> A complex vector can have zero square without vanishing. For instance $(1,i,0)\cdot(1,i,0)=0$. A singularity of the algebraic equations can therefore reveal more than a physical binary collision.

Take the projective closure by adjoining one homogeneous coordinate $t$. This $t$ is a scale coordinate, independent of physical time. The physical length represented by a homogeneous coordinate $r_e$ is $r_e/t$. The boundary at $t=0$ records relative rates of divergence. A homogeneous zero could even represent a length growing more slowly than the largest one.

## Excluding dimensions four and three

At the largest possible dimension an incidence argument forces a generic finite boundary with precisely two adjacent zero lengths, such as $12$ and $13$. The two separation vectors are null and their pairing is nonzero. The leading equations for their third derivatives conflict with the derivative of the antisymmetric position–velocity product. The proof rescales time to allow unbounded velocities. This first reduction also gives the proposed bound $d\leq3N-9$ for any $N\geq4$.

If $d=3$, a component at infinity has dimension two. The potential requires at least one homogeneous zero. Inertia leaves room for at most two. The local equations exclude a single zero and two adjacent zeros. Only two disjoint edges can remain. Their lengths are bounded on the corresponding divisors. Connectedness and the way the components intersect force the same pair throughout. These two lengths would then be constant and the remaining four would satisfy two independent levels, contradicting dimension three.

## How the proof treats singular points

In the technical argument, orders of vanishing are taken on a normalization. It separates algebraic branches even when their images meet. A rational function without poles along any divisor on a complete normal variety is constant. Connectedness is used on the projective image before passage to finite covers.

Differentiating at the boundary needs care. One rescales the time derivative to preserve orders and tracks rotation of the chosen frame. On a surface or a threefold this must also track motion along the boundary itself. Ignoring those derivatives could discard branches. The proof does not require that the physical solution actually reach the boundary in complex time.

---

# Why a surface would need three spokes | 18   /   Four bodies

For $d=2$, the boundary components are curves. Record which homogeneous lengths vanish at a typical point on each curve. Inertia and the potential leave one, two or three such edges. The local arguments treat disjoint edges, adjacent edges, three edges forming a path and three forming a triangle separately.

## The role of positivity on the original orbit

Suppose there is no component with three zero edges at a common vertex. The incidence argument in Part III of the manuscript constrains which components can meet. A local divisibility test excludes certain meetings of adjacent zeros. A triangle-only boundary would make three lengths constant and exhaust the potential at a pole. This leaves no room for the other positive terms on the physical orbit.

In the other surviving arrangement the proof gives a complementary pair $12,34$ for which the following product is identically one. Use $G=1$, $w_{ij}=m_i m_j$ and physical lengths here.

$$ \left(\frac{U r_{12}}{w_{12}}-1\right)\left(\frac{U r_{34}}{w_{34}}-1\right)=1. $$

Write $a=w_{12}/r_{12}$ and $b=w_{34}/r_{34}$. The product exceeds one on the real trajectory because $U>a+b$. Thus the boundary must have three vanishing spokes.

## Four points on a conic

Call their common vertex 0. Multiply the three relative vectors by their masses and the reciprocal of a maximal length, then take the leading terms $W_i$. They are null. The vector $W_0=-\sum_{i=1}^3 W_i$ is also null by the leading inertia equation. The coefficient $-M$ in the relative kinetic formula comes from eliminating the moving center of mass. Every physical mass is positive.

The leading angular momentum gives a fixed nonzero null direction. Use it as the point at infinity to parametrize the null conic by a line. Now four points vary on that line. Their cross ratios are functions on a second complete curve. Local expansions show that some nonconstant cross ratio has no zero. A nonconstant meromorphic function on a complete curve must take the value zero. This rules out the required surface component.

---

# The possible poles of a distance curve | 19   /   Four bodies

Now suppose $d=1$. The normalized phase extension is a complete algebraic curve. Every nonconstant signed length has a pole somewhere. At one such point call an edge maximal if its length has the largest pole order. The edges in the diagram now mark the **largest** lengths. On the preceding page we marked homogeneous zeros.

!graphs

! Up to relabeling, these are all graphs with two through five maximal edges on four vertices. Each orange segment represents a maximal edge. Positions in the drawing have no geometric meaning. A single maximal edge could not cancel in inertia. Six would make every reciprocal vanish.

## How to read the case analysis

A limit of full Gram rank places strong restrictions on the possible graph. Several other arguments work without full rank. The five-edge graph leaves a single exceptional length. A path of three forces a specific ratio of the leading squares, inconsistent with later coefficients. The triangle has three null spokes from the fourth vertex with invertible Gram matrix. A matching, two disjoint edges, also requires analysis of a rank-two rectangle. For two adjacent edges the proof includes the case where the endpoint masses agree.

For four maximal edges, the two exceptional edges must be disjoint. The last page of the argument uses a global count for those cycles. Before making that count it is essential to exclude every other possible pole. An extra pole of the counting function could change the inequality.

## The difficult star

When a single vertex belongs to all three maximal edges, the three inner lengths are smaller. Separate an inner triangle shrinking on a faster scale from one with finite nonzero lengths. A smaller divergent length needs its own estimate. In the finite case the inner force acts on a two-dimensional label space. The analysis separates a scalar force, a collinear inner limit and a singular force with nonsingular Gram matrix.

---

# Recovering a shape from the masses | 20   /   Four bodies

> In one branch of the star argument, the possible inner shapes are complex. The physical masses are real. A way to exploit this mismatch is to find a real number that distinguishes all remaining shapes.

Consider a limiting inner force of rank one and an invertible inner Gram matrix. The three signed lengths of the inner triangle are written $\ell_i$, opposite the corresponding masses $m_i$. Put $x_i=\ell_i^3$. For cyclic indices $i,j,k$ the force and the mixed Gram equation give

$$ h_i=\ell_i^2(2x_i-x_j-x_k)-(\ell_j^2-\ell_k^2)(x_j-x_k),\qquad m_i=\nu h_i/x_i . $$

The common factor $\nu$ disappears on dividing by the total inner mass. Thus the unordered scaled shape determines the normalized masses. The candidate separating number is the product of the three mass fractions,

$$ e_3=\frac{m_1m_2m_3}{(m_1+m_2+m_3)^3}. $$

## An exact computation in five systems

For distinct signed lengths the remaining coefficient conditions give five polynomial systems. Eliminate one symmetric coordinate. After separately checking the excluded fibers, the residual polynomials have degrees 46, 7, 7, 14 and 548. The last starts with a resultant of degree 1,500. Its coefficients are reconstructed over the integers using 205 small primes and a proved bound.

The second coordinate is uniquely determined by a linear remainder at each residual root. In each finite quotient algebra, consider multiplication by $e_3$ as a linear map. The checker proves its characteristic polynomial has no repeated root. It also checks that the three assigned mass fractions are distinct. These are exact nonvanishing tests, using reduction at good primes.

Complex conjugation fixes the real number $e_3$, so it fixes the projected point and the unordered shape. Distinct masses recover the labels. The real nonzero inner potential restores the scale, and each signed length is real. The remaining sign and moment argument now applies.

Repeated lengths need a separate calculation. After the scalar case, a degree-five equation and a quadratic relation suffice. The coefficient recursions yield an inconsistency in the resulting finite algebra. No passage from generic to exceptional masses by continuity is needed.

---

# The last count uses signed lengths | 21   /   Four bodies

Suppose every pole has four maximal edges. The other two lengths belong to two disjoint binaries, a partition $A\mid B$ of the labels. They approach finite nonzero limits. If the partition were the same at every pole, these two lengths would be constant. At a pole they would supply the entire potential, contradicting positivity of the four other terms on the real orbit.

## Zeros cost more than poles

First consider distinct leading centers for the binaries. Local equations leave the two frequency patterns $2:2$ and $2:1$. Write $\ell_A,\ell_B$ for the limiting signed lengths, $\mu_A,\mu_B$ for the reduced masses and $L=\mu_A\ell_A^2$, $H=\mu_B\ell_B^2$. In the unequal pattern put the faster pair first. Set $c=1$ for equal frequencies and $c=2$ otherwise. The key cancellation is

$$ g=cL(r_A/\ell_A-1)+H(r_B/\ell_B-1)=O(z^3), $$

where $z$ is the reciprocal of a maximal length. The second-order contribution of the square root matters here. Replacing lengths by their squares would lose the required cancellation.

Let $T$ be the total maximal pole order summed over the curve and $T_i$ the part due to partition $i$. When the choice of frequencies is fixed by the partition, the same function $g$ works at all these poles. The local leading ratios at another partition prevent it from vanishing identically. Its zeros have total order at least $3T_i$, its poles at most $T-T_i$. Equality of the total zero and pole orders therefore gives

$$ T_i\leq T/4 . $$

There are only three partitions. Even one ambiguity in frequency order cannot save the count. Using both functions for that partition gives $3T_i\leq2(T-T_i)$, so the three bounds sum to at most $9T/10$.

## The exceptions are part of the proof

Two ambiguities, or coincident leading centers, force masses $a,a,b,b$ up to relabeling. Part VI handles these cases by separate coefficient and sign tests, including the possible mixed frequency tie. This closes the proposed exclusion of curves. Dimension zero leaves all six distances fixed, and the rotation argument on page 3 finishes the implication.

---

# Real limits and time reversal | 22   /   Other routes

The arguments at complex infinity have real counterparts with quite different hypotheses. They can be tested without using the proposed four-body theorem.

## A family of orbits can approach a collision scale

In units $G=M=I=1$, restrict four mass fractions to a compact subset of the positive simplex. On any one constant-inertia orbit the potential gives a lower bound for all distances. That bound might shrink along a sequence of orbits if their potentials grew. The cluster notes propose a single positive separation bound across this family. They give no numerical value.

An isolated shrinking binary is impossible by the argument on pages 11–13 for any fixed body count. Two shrinking binaries can have equal limiting frequencies, so one must go beyond the first oscillation. A cluster of three can have two widely separated internal scales or a comparable triangle. In the latter case its limiting motion is a three-body relative equilibrium. Inclination and the equal-mass degeneracy enter the next corrections. These arguments do not give uniformity as a mass tends to zero.

## Reversing the history of the distances

If every labeled squared distance is even about an instant, put the instant at zero and examine $q_i(is)=x_i(s)+i y_i(s)$. The continued squared distances are real and locally positive. The sign of the force in the real equations for $x,y$ is reversed. For any pair,

$$ (x_i-x_j)\cdot(y_i-y_j)=0,\qquad r_{ij}^2=|x_i-x_j|^2-|y_i-y_j|^2 . $$

The fixed positive potential bounds these real lengths away from zero, and fixed inertia bounds them above. The two collections therefore evolve by the same repulsive linear equation with bounded coefficients. The reversal note compares their growing directions and proves equality of the initial position and velocity ranks.

In three dimensions a reversible history of this kind on a constant-inertia orbit either gives a relative equilibrium or starts with collinear positions and velocities on a perpendicular line. The latter motion lies in a fixed plane. This restriction on temporal symmetry applies for any number of bodies.

---

# From the planar problem to space | 23   /   Literature

**Four equal masses in a fixed plane.** Mitra and Cao’s December 2026 preprint uses the complex algebraic closure of mutual distances. For four bodies the six squares determine a three-by-three Gram matrix. Its determinant vanishes identically in a plane. The inertia and potential equations then leave at most three algebraically independent distances. Their proof excludes a curve, a surface and the largest possible remaining dimension by different arguments. The Illinois repository reports a complete Lean proof in this equal-mass planar setting. Its broader positive-mass planar manuscript uses additional arguments outside the formal proof.

**Three spatial dimensions.** A tetrahedron with nonzero volume has a nonzero Gram determinant. Dropping the determinant equation adds a possible fourth dimension. A real rank drop at one time does not put the whole orbit in one fixed physical plane. The dimension of an algebraic closure counts independent functions, not spatial coordinates or the number of time parameters.

## Two other December developments

On December 17 the Truth Mines project merged a Lean result on planar solutions contained in a fixed two-dimensional complex subspace of the space of body lists. Complex coefficients include rotations within the plane. Pages 8–10 instead allow a moving plane with two fixed real lists. Neither bound on the lists follows from the scalar virial equation.

On December 27 Jandhyala proposed a planar theorem for at least five bodies with all but one persistently on a moving line. The part with an instant of full collinearity is reported verified in Lean. Our moving-line note shows that the spatial hypothesis reduces to a fixed plane. If the line direction were to turn independently of the offset of the last mass, the line group would change only by a common dilation. Three line positions then determine a divided difference that rules out variation of the normalized shape.

## Nearby problems are genuinely different

The November result of Zhou fixes rotating primary centers, takes a massless particle and fixes an amended potential. It shows how elimination of velocity can expose a forced complex zero. In the unrestricted problem every body contributes to inertia and the primaries can themselves change shape. A previously announced general proof by Tibboel was withdrawn as incomplete.

---

# What remains for five or more bodies | 24   /   Open cases

> The jump from four bodies to five changes the geometry of both the internal forces and the possible limits. The proposed four-body theorem alone does not imply a fifth case.

## Three ways to check a proposed extension

**Counting poles.** The factor of three in the last count comes from the Taylor coefficients of two interacting binaries. Its strength depends on there being only three partitions and on controlling the same function at every other pole. With larger clusters more than three partitions can contribute. A prospective generalization must control the total contribution, including places at which different clusters dominate on different scales.

**Internal rotation.** Four bodies have three centered label directions, exactly the physical dimension. An inner triangle has only two centered modes. A larger cluster can have several zero-frequency directions. The analysis that recovers a triangle from its normalized mass product uses this small number of modes. The linear map in the shell proof also ceases to be square when the number of bodies exceeds four.

**Finding an increasing quantity.** The polynomial on page 15 works on a hypersurface for every mass vector. To force monotonicity on the positive-deficit part one must rule out its zeros there using the particular Newtonian force. A formula from polynomial dynamics alone is insufficient. An isotropic oscillator, for instance, permits separate circular motions in different planes with constant total inertia and changing mutual distances.

## Other restrictions and their limits

If all squared distances extend to entire functions of finite exponential type, the continuation notes give a simultaneous growth argument for arbitrary body count. Real compactness by itself yields analyticity only in a strip. The geometric approach uses the algebraic identities of the real arc without assuming such entire continuation.

The four-body proof is a mathematical proposal accompanied by exact calculations. The Lean library verifies the analytic reductions, a geometric obstruction, the finite test and the auxiliary polynomial. It leaves the boundary analysis and the full claim for four bodies to independent review. We have neither an unrestricted proof for all finite body counts nor a counterexample.

---

# Sources and verification | 25   /   Reading guide

## Primary work consulted

**Planar four bodies.** A. Mitra and P. M. Cao, [Saari’s conjecture for four equal masses in the plane](https://arxiv.org/abs/2612.01111v2), revised 7 December 2026. See also the [Illinois verification notes](https://saariproject.web.illinois.edu/) and the [pinned manuscript and Lean library](https://github.com/am610/SAARI/tree/fee0cb5e09ac1836946ad67e22ab1bbdc9f90dca). The broader manuscript is a proposed positive-mass result. We inspected the theorem interfaces and selected proof steps. We did not rebuild that external library.

**Other December work.** [Truth Mines, change 740](https://github.com/tomato414941/truth-mines/pull/740), merged 17 December 2026. V. Jandhyala, [All bodies but one on a moving line](https://hexagonmath.org/2612.09343v1), 27 December 2026, preprint. The latter’s moving-line restriction is essential to the proof as stated.

**Celestial mechanics.** R. Moeckel, [A proof of Saari’s conjecture for the three-body problem](https://doi.org/10.3934/dcdss.2008.1.631), 2008, and [Partially rigid motions](https://arxiv.org/abs/2407.17812), 2024. A. Chenciner, [The Lagrange reduction of the N-body problem](https://arxiv.org/abs/1111.1334), 2011. R. Montgomery, [Oscillating about coplanarity](https://arxiv.org/abs/1811.00608), 2018, uses zero angular momentum. F. Diacu, E. Pérez-Chavela and M. Santoprete, [The collinear case](https://arxiv.org/abs/0909.4909).

**Related statements.** Q. Zhou, [The planar circular restricted problem](https://arxiv.org/abs/2611.33570), 25 November 2026. P. Tibboel, [Withdrawal of the general claim](https://arxiv.org/abs/2212.09718v7), 14 October 2026.

**Local multiplicity.** G. Binyamini, [Multiplicity estimates, a Morse-theoretic approach](https://arxiv.org/abs/1406.1858), Theorem 3 and Propositions 11–12.

## Reproducing the results

The sibling directory **lean** contains a pinned Lean 4.19 and Mathlib project. Its downstream acceptance file states the shell conclusion in physical time and checks the hypotheses in three Cartesian dimensions. The orbit test constructs exact unequal-mass circular solutions. The axiom reports use only propositional extensionality, classical choice and quotient soundness.

The **checks** directory contains the interval certificates. The **visualization** directory generates the viewer. For the four-body proof see [the proof map](https://github.com/nazeeh111/open-physics/tree/main/problems/saari/notes/geometry) and [the replay guide](https://github.com/nazeeh111/open-physics/blob/main/problems/saari/VERIFY.md). Each arithmetic check verifies specified calculations. The surrounding mathematical implications must be reviewed as well.
