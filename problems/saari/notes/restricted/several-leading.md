# Several leading masses at a collinear relative equilibrium

**Theorem proposed for review.** Fix $2\le k<N$. Choose $k$ positive reference masses and a collinear relative equilibrium of these bodies satisfying the [spectral test](../collinear-local.md). For each $A\ge1$ there are a neighborhood of the reference masses and pair distances, and a $\delta>0$, with the following property. Use the units of the reference system with $G=1$. Consider $N$ spatial Newtonian bodies with positive masses, the first $k$ of which have masses and mutual distances in that neighborhood at one instant. Assume at the same instant that
$$
 \begin{aligned}
 \max_{1\le i<j\le k} |\dot r_{ij}| &<\delta,\qquad
 \frac{\max_{i<j}r_{ij}}{\min_{i<j}r_{ij}}\le A,\\
 \frac{m_{k+1}}{\min_{1\le i\le k}m_i}&<\delta,\qquad
 m_{j+1}/m_j<\delta\qquad(k+1\le j<N).
 \end{aligned}                                                       \tag{1}
$$
If the scalar inertia about the barycenter is constant on a collision-free interval of positive duration containing the instant, the motion is a relative equilibrium. For $N>2k+3$ no such motion exists. The reference masses may be chosen outside a proper algebraic set for every $k$, in any ordering.

Only the limiting heavy configuration is specified. The velocities of the small bodies are unrestricted. Even the heavy velocities are constrained only through instantaneous edge rates. The limiting collinear rotation can have an arbitrary spatial orientation. The theorem with just two leading masses in the [ordered hierarchy](hierarchy.md) removes the need to specify any reference state.

## 1. The heavy limit

If either conclusion fails, take a sequence with the neighborhoods shrinking to the reference data and $\delta$ tending to zero. Center each solution at its barycenter. A reference heavy distance stays bounded above and below, so every distance does too by (1). The [relative velocity bound](../rate.md) gives bounded relative velocities, and centering gives bounded absolute data. Pass to a convergent subsequence. Choose an analytic arc as in the ordered hierarchy proof, using the polynomial description of constant inertia and the same strict angular momentum deficit for a failure of rigidity. The conditions on the edge rates are semialgebraic since $\dot r_{ij}=(q_i-q_j)\cdot(\dot q_i-\dot q_j)/r_{ij}$. We can include the small ratios among the arc coordinates. The mass orders in the resulting parameter $u$ are
$$
                 d_1=\cdots=d_k=0<d_{k+1}<\cdots<d_N.
$$

At order zero the heavy bodies form a positive-mass problem of their own with constant inertia. Choose the reference angular speed as unit. The limiting positions agree up to isometry with the centered reference positions $X_i e_1$. Write $A_0$ for the self-adjoint matrix of inverse cubes at these points used in the spectral test, with eigenvector $X$ of eigenvalue one. The heavy accelerations at this instant are $-X_i e_1$. All components of velocity along the line agree because the edge rates vanish, and are zero by centering. Write $V,W$ for the lists of the other two components, and use the limiting mass inner product. The constant potential $U=\sum_{i<j\le k}m_i m_j/r_{ij}$ gives
$$
 0=U''=\|X\|_m^2-\langle V,A_0 V\rangle_m-\langle W,A_0 W\rangle_m .
$$
Indeed the gradient per unit mass is the acceleration, and the transverse Hessian is $-A_0$ in each direction. The virial identity gives $\|V\|_m^2+\|W\|_m^2=U=\|X\|_m^2$. On centered lists the smallest eigenvalue of $A_0$ is one with simple eigenline $X$. Consequently $V,W$ are multiples of $X$ with the two multipliers having squared sum one. These are exactly the velocities of a rigid rotation. Uniqueness gives that rotation in the heavy limit.

As in the ordered hierarchy proof, orient the conserved angular momentum of the full motion along $e_3$ and normalize $|L|/I$ to one analytically along the arc. This uses only nonzero limiting angular momentum, and does not change the limiting units. The heavy positions are constant at order zero in the resulting rotating frame. In particular the same identities for $\mathcal E$ and the axial angular momentum hold.

## 2. The number of stationary test points

The induction on the mass orders from the ordered hierarchy now applies with the [collinear array theorem](collinear-centers.md). Below order $d_j$ the dynamics of the labels below $j$ use only stationary limiting positions, and all coefficients there are exponential polynomials in time. At order $d_j$ of $\mathcal E$ those labels still use only such coefficients, since the two factors in each square vanish at order zero. Thus the limiting label $j$ sees only the rotating heavy masses and has spherical observable an exponential polynomial by the Jacobi identity. It must be stationary and have zero height. This proves the induction for every light label.

There are exactly $k+3$ possible locations. On the line, with $a_i=X_i$ for the heavy coordinates, use
$$
            f(x)=x-\sum_{i\le k} m_i (x-a_i)/|x-a_i|^3.
$$
There is one zero in each of the $k+1$ intervals by strict increase and the limits at the ends. At such a zero put $A(x)=\sum_{i\le k}m_i/|x-a_i|^3$. Choose any adjacent heavy point $a_h$, so no heavy point is strictly between it and $x$. Subtract its equilibrium equation from $f(x)=0$ and divide by $x-a_h$. Writing $\phi_i(x)=(x-a_i)/|x-a_i|^3$ gives
$$
     1=\frac{m_h}{|x-a_h|^3}+
       \sum_{i\ne h}m_i\frac{\phi_i(x)-\phi_i(a_h)}{x-a_h}
        <\frac{m_h}{|x-a_h|^3}\le A(x).
$$
Every difference quotient in the sum is strictly negative because the corresponding interval contains no singularity of $\phi_i$.

Off the line consider the function
$$
       F(x,R)=R/2+\sum_{i\le k} m_i(R-2a_i x+a_i^2)^{-1/2}
$$
on the convex region $R\ge x^2$ with the collision points removed. This is also the epigraph intersected with the strict linear inequalities for positive squared lengths. The Hessian from the collinear array proof is positive definite there. The function tends to infinity at collisions and as $R$ tends to infinity, hence has a unique minimum. A boundary minimum would satisfy $f(x)=0$ by differentiation along $R=x^2$. But $F_R=(1-A(x))/2<0$ there. Thus the minimizer is interior. Its two preimages $y=\pm\sqrt{R-x^2}$ are exactly the off-line equilibria since the coordinate change has nonzero Jacobian at $y\ne0$ and the vertical force requires $z=0$.

Every light label must use a different point by (1). This proves $N-k\le k+3$. We will also use that the static derivative at every one of the sites is invertible. On the line its diagonal entries are $1+2A(x),1-A(x),-A(x)$. Off the line the planar Hessian is positive definite by the invertible coordinate change at a critical point, and the vertical entry in the rotating force derivative is $-1$.

## 3. No extreme harmonic in the heavy subsystem

Use the construction of weights $n-\ell(\lambda)$ from the ordered hierarchy. It uses only analyticity, stationary limiting positions and a constant linearization at order zero, so it applies here. If any nonzero exponent occurs, the part of weight zero is a nonconstant formal solution with constant order-zero data. Its heavy subsystem is autonomous, has just the limiting masses, and has the constant limiting values of the inertia, angular momentum and $\mathcal E$. All positive powers of $u$ in this subsystem have only nonzero exponents, of strictly positive $\ell$.

Suppose the heavy series of weight zero are nonconstant. At their first nonconstant power of $u$, write $V=(U,W,DZ)$ for the rotating velocity coefficient and $Z$ for the height coefficient. These satisfy the linear modes of the collinear spectral test. In detail the coefficient of the rotating position solves the homogeneous linearized equation since all lower coefficients of positive degree vanish. Thus
$$
 \begin{aligned}
 D^2U-2DW&=(1+2A_0)U,\qquad D^2W+2DU=(1-A_0)W,\\
 D^2 Z&=-A_0 Z,\qquad
 U\cdot_m U+W\cdot_m W+DZ\cdot_m DZ+Z\cdot_m Z=0 .
 \end{aligned}
$$
The last identity is the coefficient of twice that degree in $\mathcal E=0$ at weight zero, with the bilinear mass inner product. The lists are centered and perpendicular to $X$ by the linear terms in the center, inertia derivative and angular momentum identities, exactly as in the spectral test. These identities are valid also for the formal complex coefficients.

The remaining modes are simple. For every mass eigenvalue $\lambda>1$ of $A_0$, the oscillatory rates are $\pm i\sqrt\lambda$ vertically and $\pm i\sqrt{P(\lambda)}$ horizontally, pairwise distinct by hypothesis. The horizontal real rates have squares
$$
       \big(\lambda-2+\sqrt{9\lambda^2-8\lambda}\big)/2,
$$
strictly increasing for $\lambda>1$. Thus the coefficient is a finite sum of constant eigenvectors times exponentials. A nonconstant time polynomial multiplying an exponential would require a multiple characteristic root.

From the rates actually present choose one, say $s$, uniquely maximizing a real linear functional on the complex plane. At rate $2s$ in the quadratic identity only its self-product can occur. This product is nonzero. At a real rate the eigenvector can be chosen real with positive squared norm. At a vertical rate the multiplier of the squared height amplitude is $1-\lambda\ne0$. At an oscillatory horizontal rate the multiplier of the squared first velocity amplitude is $1-\gamma^2\ne0$, with $\gamma>1$ as in the collinear spectral test. Multiplying any of these vectors by a nonzero complex scalar preserves nonvanishing of its bilinear square in the indicated form. This contradiction proves that the heavy part of weight zero is constant.

## 4. Returning to positive masses

Consider the first light label with nonconstant part of weight zero. The finiteness induction on weights less than its mass order in the ordered hierarchy proof is unchanged. The earlier positions are constant at weight zero, and every later mass enters at strictly higher weight. The term of $\mathcal E$ at the chosen mass order therefore forces the spherical observable of that label at weight zero to be a finite sum. Explicitly the formal Jacobi identity gives $2F=(DX_j)^2+(X_j)_z^2-C_J$ with $C_J\in\mathbb C$, since terms of positive degree at weight zero have no zero frequency. Its sources are the constant heavy positions. The formal version of the collinear array theorem gives stationarity, contradicting the choice of label. Thus there are no nonzero exponents.

Finally the polynomial argument from the ordered hierarchy applies. All heights at orders preceding the first rotating velocity vanish, since the static vertical equations first force the equal heavy heights to vanish by centering and then do so for each light height. At the first nonzero velocity order the highest coefficient in time of that velocity belongs to the kernel of the static derivative. The heavy block on centered lists has diagonal blocks $1+2A_0,1-A_0,-A_0$. Its sole kernel direction is rotation, killed by the linear coefficient of the axial angular momentum identity. The light blocks are invertible as proved above. This leaves zero for the highest coefficient, a contradiction.

The rotating velocity is therefore identically zero on the arc by analyticity. This proves the positive-mass assertion. The argument gives no explicit neighborhood or mass threshold and makes no claim for simultaneous collapse of distance scales.
