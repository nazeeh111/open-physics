# An imaginary-time rank test for every number of bodies

The imaginary-time method in section 5 of [Jandhyala’s 27 December 2026 preprint](https://hexagonmath.org/pdf/2612.09343v1) starts at a collinear crossing with transverse velocities. Here the assumption is a symmetry of the distances in **time**. There is no imposed line or label permutation. The comparison uses real three-space, but its rank step works in any Euclidean dimension.

**Theorem.** Consider a collision-free positive-mass Newtonian solution of constant centered scalar inertia. Suppose that for some interior instant, taken as zero, every labeled squared distance is even in a neighborhood of zero. In a barycentric inertial frame the spans of the initial positions and velocities have equal dimension. In three dimensions there are just two possibilities.

1. The initial positions have rank two and the orbit is a relative equilibrium.
2. The initial positions have rank one, the velocities span a perpendicular line and the entire orbit is contained in a fixed plane.

Thus no genuinely spatial counterexample can have a reversible distance history. Under the same constant-inertia hypothesis a noncollinear planar configuration with all centered velocities perpendicular to its plane cannot even occur once, regardless of any symmetry assumption on the later real motion. The theorem does not settle the rank-one planar alternative.

## Continuing along the imaginary axis

Use $G=1$ and positive potential. In complex time the squared distance uses the bilinear dot product. Local analyticity and evenness imply that $q_i(is)=x_i(s)+i y_i(s)$ for real $s$ has real positive squared distances initially. At zero
$$
 x_i=q_i(0),\quad x_i'=0,\quad y_i=0,\quad y_i'=v_i(0).
$$
With centered coordinates and primes referring to $s$, we have
$$
 x_i''=\sum_{j\ne i}m_j(x_i-x_j)/r_{ij}^3,\qquad
 y_i''=\sum_{j\ne i}m_j(y_i-y_j)/r_{ij}^3,\qquad
 r_{ij}^2=|x_i-x_j|^2-|y_i-y_j|^2.
$$
Continue this real analytic system on the region of positive differences of squares. The equations $(x_i-x_j)\cdot(y_i-y_j)=0$, $I=\sum_{i<j}m_i m_j r_{ij}^2/M$ and $U=\sum_{i<j}m_i m_j/r_{ij}$ hold at first, hence throughout that continuation by analyticity. Here $M$ denotes total mass. The last two constants give uniform positive lower and finite upper bounds on each $r_{ij}$. Thus the equations for the individual coordinates are linear equations with coefficients bounded along this orbit. Grönwall’s inequality precludes a finite-time blowup of those coordinates or velocities. This proves continuation for all real $s$, without an assumption about other rays in complex time.

Let $X,Y$ have columns $\sqrt{m_i}x_i,\sqrt{m_i}y_i$. By double centering,
$$
 X^{\mathsf T}X-Y^{\mathsf T}Y=O(1),\qquad
 X^{\mathsf T}Y+Y^{\mathsf T}X=0 . \tag{1}
$$
Indeed the centered Gram matrix of the complex positions is recovered linearly from the real bounded array of squared distances. Let $P,V$ be the real initial spans of $x$ and $y'$ in physical space. The columns of $X$ remain in $P$ and those of $Y$ in $V$, by uniqueness for the linear equations.

## Every nonzero singular value grows

Both matrices satisfy $Z''=ZA(s)$, with the same real symmetric matrix on labels. On the centered label space it satisfies
$$
 \alpha^2\mathrm{Id}\le A(s)\le\beta^2\mathrm{Id},\qquad
 \alpha^2=M/\sup_{s,i\ne j}r_{ij}^3,\quad
 \beta^2=M/\inf_{s,i\ne j}r_{ij}^3 .
$$
This follows from the pair form and the weighted variance identity. For every scalar row combination $u$ of $Z$, $f=|u|$ obeys $f''\ge\alpha^2 f$ wherever positive, by Cauchy–Schwarz. For $X$ the initial derivative is zero, so $f(s)\ge f(0)\cosh(\alpha s)$ for $s\ge0$. For $Y$ it is $f(s)\ge |u'(0)|\sinh(\alpha s)/\alpha$. Compare on the initial positive interval; a first later zero would contradict the respective bound. The second comparison uses the right derivative at zero.

On the unit spheres in $P,V$ the respective initial norms on the right are bounded below by positive numbers whenever the sphere is nonempty. Hence all nonzero singular values of each matrix go to infinity, with ranks $\dim P,\dim V$ for $s>0$. The bounded difference in (1) forces the ranks to match. If the larger rank exceeded the smaller, a unit vector in the larger row space orthogonal to the smaller row space would contradict (1).

## Why three dimensions matter

For $s>0$ let $J_s:P\to\mathbb R^N$ be the right inverse of $X$ taking values in its row space. The singular value estimates give $\|J_s\|\to0$. Multiply (1) on both sides by this inverse and its transpose. The maps $YJ_s:P\to V$ have Gram matrices tending to the identity, while the projection of each $YJ_s$ onto $P$ is skew-symmetric. A subsequence therefore converges to an isometry $T:P\to V$ whose projection onto $P$ is skew. Equal dimensions make this isometry onto.

Dimension three would give an invertible skew map in odd dimension. In dimension two the two planes share a nonzero vector. The projected isometry then attains norm one. A skew map of a real Euclidean two-plane has its two singular values equal. Hence projection loses no norm at all, so $P=V$. In dimension one the skew map is zero and the lines are perpendicular. Both surviving cases place all initial positions and velocities in one fixed plane, which is preserved by Newton’s equation.

In the dimension-two case, the derivative of each squared distance at zero is zero. By centering this gives $X(0)^{\mathsf T}Y'(0)+Y'(0)^{\mathsf T}X(0)=0$. Every linear dependence of the columns of $X(0)$ also annihilates $Y'(0)$ since the latter takes values in the same plane. Thus $v_i(0)=\omega Jq_i(0)$ for a quarter turn $J$ of that plane and a scalar $\omega$. Write $a$ for the vector of accelerations and use the mass inner product. With $K=\sum_i m_i|v_i|^2$ twice the kinetic energy, $K=\omega^2 I=U$ and
$$
 0=U''(0)=\|a\|_m^2-\omega^2 U,\qquad \langle a,q\rangle_m=-U .
$$
The Hessian term is $-\omega^2 U$ by the pair formula and vanishing first length derivatives. Equality in Cauchy–Schwarz forces $a=-\omega^2 q$. The uniform rotation is a solution through the data and uniqueness proves the claim.

For the asserted perpendicular-velocity consequence, reflection in the plane fixes the positions and negates the velocities. Uniqueness then makes every distance even. The ranks would be two and at most one, a contradiction. Similarly, a collinear instant at which every velocity is transverse must have all velocities on a single perpendicular line. In the latter assertion centering removes the common translation and boost.

## A quantitative restriction at a collinear transverse instant

There is also a direct bound on angular momentum in the rank-one alternative. Write the planar imaginary solution as scalar lists $x,y$ on the two perpendicular axes and use light-cone coordinates $p=x+y$, $q=x-y$. Order the labels by the initial $x$. For every ordered edge $i<j$, the differences $p_e=p_j-p_i$ and $q_e=q_j-q_i$ remain positive since $p_e q_e=r_e^2$ never vanishes. Define
$$
 \theta_e=\tfrac12\log(p_e/q_e),\qquad
 W_e=(p_e' q_e-p_e q_e')/2=r_e^2\theta_e',\qquad
 w_{ij}=m_i m_j/M .
$$
The sum $C=\sum w_e W_e$ is constant by symmetry of the common force matrix. At zero its absolute value equals the physical angular momentum magnitude. The continued kinetic identity is
$$
 \sum w_e\big(r_e^2(\theta_e')^2-(r_e')^2\big)=U.
$$
For $F=\sum w_e W_e\theta_e$ one has $F'\ge U$. To see the sign of the force part, group by triples $i<j<k$ and put $a=ij,b=jk,c=ik$. Let $k_e=r_e^{-3}$. The sum of their three contributions to $\sum w_e W_e'\theta_e$ is
$$
 \frac{m_i m_j m_k}{2M}(p_a q_b-p_b q_a)
 \left[(k_b-k_c)(\theta_a-\theta_c)+(k_a-k_c)(\theta_c-\theta_b)\right].
$$
Both differences in the $k$ variables are positive. The rapidity $\theta_c$ lies between $\theta_a,\theta_b$ since $p_c/q_c$ is a weighted average of their two ratios. Thus this expression is nonnegative. The kinetic identity gives the rest of the estimate.

Let $\beta=\sqrt{M/\inf r_{ij}^3}$ on the imaginary axis. Each scalar list and its derivative is $O(e^{\beta s})$ for $s\ge0$ by the first-order norm estimate on $(\beta p,p')$ and $(\beta q,q')$. Since the products of gaps are bounded above and below and all gaps add positively, the ratios of any two $p$ gaps are bounded above and below by positive constants. The same holds for $q$. Indeed the longest gap times the other list’s longest gap is bounded, whereas the product on any shorter gap is bounded below. Hence all $\theta_e$ differ by bounded amounts, and $|\theta_e|\le\beta s+O(1)$.

Each $W_e$ is bounded too. To see this, let $P=p_N-p_1>0$. The endpoint forces give $0<P''\le C_1 P$ for some fixed $C_1$ since the coefficients are bounded. Any positive function on the full line with $P''\le C_1P$ satisfies $|P'|\le\sqrt{C_1}P$, by forward and backward comparison with the constant-coefficient equation. In particular $\sup_{|t-s|\le1}P(t)\le C_2 P(s)$. The equations for each gap now give $|p_e''(t)|\le C_3P(s)$ over this unit interval. A unit-time difference bounds $|p_e'(s)|$ by $C_4 P(s)$. The same holds for $q$, proving the claim.

It follows that $F=C\theta_{12}+O(1)$, so integrating $F'\ge U$ yields
$$
 |L|=|C|\ \ge\ U/\beta>0 .
$$
This excludes a collinear transverse instant altogether at zero angular momentum. Since $\inf r_{ij}\ge\min_{i<j}m_i m_j/U$, the lower bound can also be written solely in terms of the masses and $U$. This inequality alone does not force equality in the angular momentum bound $|L|^2\le IU$.
