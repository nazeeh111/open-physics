# A star pole cannot have three shrinking inner lengths

Use the [maximal-star reduction](star-reduction.md) at a pole of a nonconstant signed distance curve of a constant-inertia spatial four-body solution. Suppose the three maximal edges are $14,24,34$. This note addresses the case in which an inner length tends to zero. The argument is local at this pole and allows arbitrary positive masses.

The two faster zeros were excluded directly in that reduction. Thus all three inner lengths have common order $e>0$, normalizing the maximal lengths to order $-1$. [The slow-clock proof](star-slow.md) deals with the case of zero scaled scalar derivative. Here the scaled scalar derivative is nonzero. We will show first that the leading triangle must be isosceles in the mass parameters, then compare two successive orders of the exterior forcing. The triangle itself is complex and need not be a real Euclidean triangle.

## The two frequency indices

Write $d=1/e>0$ and take $x$ of order $e$ such that the physical derivative is $x^{-3/2}\mathcal E$ with $\mathcal E=x\partial_x$. This is possible by integrating the time differential, of positive primitive order $3e/2$, and taking a fractional power of the primitive so that the primitive is $2x^{3/2}/3$. Thus $x^3\partial_{\rm time}^2=F(\mathcal E)$ with $F(j)=j(j-3/2)$. From here on use orders in $x$. Let $X$ be the two inner position columns in mass-orthonormal coordinates, $w$ the exterior center difference. The rescaled inner Gram and force limits are $G=(x^{-2} X^\mathsf T X)_0$ and $L=(x^3 A)_0$, using the notation of the reduction.

The following projection justifies using the scaled equations even if $L$ is scalar. Once it is established we have $\operatorname{tr}G=\operatorname{tr}(GL)=0$ by (3) there and cancellation of the leading potential.

In the original bounded moving frame one inner column $u$ and $w$ have independent leading null vectors and a second inner column $v$ may be chosen to have zero leading vector. This is a constant change of basis. The columns $u,v,w$ and their Euler derivatives are $O(x^{-d})$. Their four inner products of positions alone are $O(x^2)$, and those of Euler velocities alone are $O(x^2)$ by differentiating the position products twice and using the bounded force coefficients and $x^3X^\mathsf T F_{\rm ext}=O(x^{3+d})$. In the plane of $u,w$ the inverse Gram matrix has off-diagonal entry $O(x^{2d})$, lower diagonal entry $O(x^{2+4d})$, and upper diagonal entry $O(x^{4d})$ since $w^2=O(1)$. The projections of both $v$ and $\mathcal E u$ have coefficients $O(1),O(x^{2+2d})$ by their products with $u,w$. Their squared norms are $O(x^2)$, hence their normal components are $O(x)$. Therefore $v\cdot\mathcal E u=O(x^2)$, and the other pairing follows by the product rule.

At least one eigenvalue of $L$ is negative real, by (4) of the reduction in this clock. A repeated eigenvalue $\lambda$ is impossible. Indeed the block of scaled position and velocity products, with velocity $x^{3/2}X'$, satisfies the limiting product equation (2) of the reduction. The eigenvalues on either factor are roots of $F(j)+\lambda=0$. Their sums cannot include two. The distinct roots sum to $3/2$ and a repeated summand would require $\lambda=1/2$. This argument uses triangularization and does not require diagonalizability. Thus $L$ has a complex orthonormal eigenbasis with distinct eigenvalues and $G$ is strictly off-diagonal and nonzero there. Denote its off-diagonal entry by $g$.

Take $u,v$ to be the corresponding columns with $u$ the one carrying the leading normalized inner line. Put $\widehat u=u/x,\widehat v=v/x$. Their Gram limit is nondegenerate. In a bounded frame for these two columns their Euler derivatives are bounded by the mixed and velocity products already proved. The actual construction takes the two columns and their unit normal, and makes their Gram matrix constant by an analytic change of basis. In this frame the exterior column $W=x^{1+2d} w$ is bounded, since its scalar products with both columns are bounded and $W^2$ tends to zero. It pairs nontrivially with $\widehat u$ and trivially with $\widehat v$ in the limit. The derivative of the frame is bounded for $\mathcal E$, by the same inner product bounds.

The limiting Euler derivatives of the unscaled inner columns, divided by $x$, are multiples of their respective limiting columns. Indeed each such derivative vector has zero square and pairs to zero with the column itself by the diagonal product equations. In dimension three a null vector orthogonal to a nonzero null vector is proportional to it. Write the two multipliers as $A,B$ with $A+B=2$ by the product rule. In the rescaled frame the limiting skew rate has eigenvalues $A-1,B-1,0$ and $W_*$ is on the second null line. The exterior acceleration $w''$ is a combination of $w,u,v$ with coefficients $O(x^{3d})$. Its scaled equation has zero leading right side. Thus $F(B-1-(1+2d))=0$. In summary
$$
 A=-a,\quad B=2+a,\quad a\in\{2d,2d+3/2\},\qquad
 \lambda=-F(A),\quad \theta=-F(B),\quad
 \rho=\theta/\lambda=\frac{(a+2)(a+1/2)}{a(a+3/2)}>1 .              \tag{1}
$$
Both frequencies squared are negative in these units. In particular $(\operatorname{tr}L)^2/\det L$ is real and strictly greater than four.

## The triangle of potential terms

Index the three inner edges by the omitted vertex, and write $w_i=m_j m_k$ for the mass products, $R_i$ for the leading signed lengths after division by $x$. Set $z_i=w_i/R_i$. The trace and potential give
$$
                     \sum z_i=0,\qquad \sum w_i^3/z_i^2=0 .           \tag{2}
$$
The $z_i$ are noncollinear over the reals, by the second equation and positivity. Put $D_i=-\operatorname{Re}(z_j\overline{z_k})$, $s_i=|z_i|^2=D_j+D_k$. Then
$$
                    w_i^3=C D_i s_i^2,\qquad C>0 .
$$
Indeed $\sum D_i\overline z_i^2=0$ by substituting $z_3=-z_1-z_2$. These three complex squares span a real plane, since otherwise the $z_i$ lie on two perpendicular lines and cannot sum to zero without collinearity. So the real relation is unique up to scale. Positivity of $w_i$ and $\sum D_i>0$ give the sign. All $D_i>0$.

[The sign calculation](star-norm.md) shows that for distinct $D_i$ the quantity $(\operatorname{tr}L)^2/\det L$ cannot be real. Equal $D_i$ give equal corresponding masses. The all-equal case makes $L$ scalar by (2), which is already excluded. Relabel and scale the inner masses to $(1,1,k)$ and take the $z_i$ proportional to $1+i\sqrt y,1-i\sqrt y,-2$. Here $y>1$. The positive mass ratio and a representative of the force matrix, up to common nonzero scalar, are
$$
 k^3=\frac{(1+y)^2}{8(y-1)},\qquad
 \begin{pmatrix}
 -16 k^3+k(1-3y)&i\sqrt{k(2+k)y}(3-y)\\
 i\sqrt{k(2+k)y}(3-y)&(2+k)(1-3y)
 \end{pmatrix}.                                                  \tag{3}
$$
The basis is the binary $12$ and its complementary inner displacement, normalized by the square roots of their reduced masses. Conjugation or reversing one axis fixes the sign of the imaginary entry. The trace is real and nonzero. The discriminant of (3) equals
$$
 -4 y(y-3)^2 (k y-k-2)(k y-k+2y)/(y-1)^2 .
$$
It must be positive by (1). Since $k\ge1$, we get $1<y<3$ and $k>1$. The first diagonal entry is strictly below the second, because $-16k^3+2(3y-1)<0$. Thus the slow eigenvector, of smaller absolute eigenvalue, is proportional to $(i h,1)$ with $0<h<1$. Take the other proportional to $(1,-i h)$, using a common normalizing factor. Let $t=\sqrt{(2+k)/k}>1$. The labels of $u,v$ in the three inner positions, up to a common scalar, are
$$
 p=(-ih-1/t,ih-1/t,2/(kt)),\qquad
 q=(-1+ih/t,1+ih/t,-2ih/(kt)).
$$

Let $c_i$ be the coefficient of $x^d$ in the leading signed exterior reciprocal. Then $c_i^2$ is a common nonzero multiple of $1/p_i$. Put $P_*=m_4\sum m_i c_i$. We have $P_*\ne0$. Indeed take the common scale so $p_3=1$. Then $p_1,p_2=-k(1\pm iht)/2$. The last signed reciprocal may be set to one. Cancellation would require the first two reciprocal roots to be conjugates. Squaring the resulting condition on their real part gives
$$
              k^3=4(1/R-1/R^2),\qquad R=\sqrt{1+h^2t^2},
$$
impossible since the right side is at most one.

## The horizontal equations to the required order

Use relative orders through $J=1+d$ for $d<1$, through $J=2$ for $d>1$, and through $J=3$ for $d=1$. The following construction explains why the leading plane equations suffice despite possible tilts of the instantaneous plane.

In the bounded frame for the rescaled inner columns, the skew connection for $\mathcal E$ has eigenvalues $0,\pm(a+1)$ at order zero. One may remove its corrections successively by orthogonal changes tangent to the identity at every positive order less than $a+1$. At order $j$ the operator on skew matrices is $j+\operatorname{ad}_{S}$ with eigenvalues $j,j\pm(a+1)$, by the three-dimensional cross product description. The sole possible endpoint resonance is $a=2,J=3$. There its unremoved coefficient interchanges the normal and the plane, so it does not affect any plane equation at that order. These formal changes only require a discrete Puiseux lattice. Equivalently all computations may be truncated at $J$.

Use null axes in the plane with product one. To account for the constant connection multiply the minus and plus components by $x^{-1-a},x^{1+a}$ respectively. In this notation the horizontal components of $u,v$ are written
$$
        (x^A U,\ g x^B C),\qquad (x^A B_*,\ g x^B V),
        \qquad (U,V,B_*,C)_0=(1,1,0,0).
$$
A constant null rescaling fixes the first amplitude. Here $U,V$ denote series only in this section. The exterior forcing on the scaled inner columns starts at relative order $1+d$ since $x^2 F_{\rm ext}=O(x^{2+3d-(1+2d)})$ in the bounded frame. In the normal direction the homogeneous positive relative exponents are $a+1/2$ for $u$ and $a+1$ for $v$ by (1). The earlier of these and $1+d$ is strictly above $J/2$ in all cases. The usual first-coefficient test therefore puts both normal components of the rescaled inner columns above $J/2$. They do not contribute to any of their products through $J$. At first exterior order the normalized exterior column $W$ lies on the plus axis. For $d=1$ we need its next relative order one as well. Its equation to this accuracy is free, and the plus component has roots zero and $\pm3/2$ with only one of the two signs occurring. The minus and normal components have no positive root through one. The force on $W$ is $O(x^{3+3d})$ in that equation. Thus $W$ has no change through relative order one in this frame.

For an inner edge with label differences $(\alpha_i,\beta_i)$ in the $u,v$ basis put
$$
   t_i=\beta_i/\alpha_i,\qquad \phi_i=w_i\alpha_i\beta_i/R_i^3,\qquad
   H_i=(U+t_i B_*)(V+C/t_i).
$$
Here use actual normalized labels for $\phi_i$. The ratios $t_i$ can be computed directly with $p,q$ of (3). All are finite, distinct and nonzero. Since $R_i^2=2g\alpha_i\beta_i$, the scaled inner potential divided by $g$ and the three force entries are
$$
 \begin{aligned}
 xU_{\rm inner}/g &=2\sum_i\phi_i H_i^{-1/2},\\
 (L_{11}(x),L_{12}(x),L_{22}(x))&=
          \sum_i\phi_i (t_i^{-1},1,t_i) H_i^{-3/2}.
 \end{aligned}                                                    \tag{4}
$$
The three moments at zero are $\lambda,0,\theta$, which determine $\phi_i$ uniquely. In the horizontal equations apply $F(A+\mathcal E)$ to $(U,B_*)$ and $F(B+\mathcal E)$ to $(C,V)$ as column vectors, and add the action of $L(x)$ on each. The result is the exterior forcing.

At order $1+d$ only the second vector receives a force. Its components are
$$
     -\frac{P_*}{2g}(1,\zeta),\qquad
       \zeta=\frac{\sum_i m_i c_i q_i/p_i}{\sum_i m_i c_i}.
$$
This follows by inserting the signed leading reciprocals in the force on each column and using $p_i c_i^2$ constant, with the common normalization of $p_i$ restored. In particular $p_i c_i^2$ is minus the reciprocal of twice the leading plus component of $W$ when the first amplitude of $u$ is one. The scaled exterior potential divided by $g$ has coefficient $P_*/g$.

## The first two orders

Write $P=\sum_i\phi_i/t_i^2$, $Q=\sum_i\phi_i t_i^2$. These are moments, not the Gram entries of the earlier arguments. At shifted order $j>0$ the mixed coefficients $b=[B_*]_j,c=[C]_j$ have homogeneous matrix
$$
 M_j=
 \begin{pmatrix}
 F(A+j)-\theta/2&-3\lambda/2\\
 -3\theta/2&F(B+j)-\lambda/2
 \end{pmatrix}.
$$
The diagonal coefficients $[U]_j,[V]_j$ have matrix $N_j$ obtained by exchanging $\theta,\lambda$ only in the two diagonal entries. Their right side includes $3(Pc,Qb)/2$. These assertions are the linear parts of (4). The determinants are
$$
 \det M_j=-(j-1)(2j+1)(-2j^2-3j+2(a+1)^2)/4,\qquad
 \det N_j=-j(2j+3)(-2j^2+j+2(a+1)^2+1)/4 .
$$
The diagonal determinant never vanishes for $0<j\le J$ except possibly at the endpoint $J=3$ when $d=1$, where it is also nonzero by substitution. At an unforced first fractional order the potential requires $\theta b+\lambda c=0$, so the two equations reduce to $E_1 b=E_2 c=0$, where
$$
 E_1=(j-2-2a)(j+1/2),\qquad E_2=(j+2+2a)(j+1/2).
$$
As $E_2\ne0$, no such order occurs before the first exterior forcing. The same argument applies after an integer order, as products of earlier integer powers cannot produce a new fractional power. For $d=1$ the only exterior terms used after order two come from the order-one series. Thus through the stated orders the recurrences apply without an intervening fractional term.

At order one $\theta b+\lambda c$ is nonzero since the full potential is a nonzero constant, and its scaled version has order one. The mixed column is a multiple of $(-(2a+3),2a+1)$. Divide every coefficient at order $j$ by the $j$th power of this common nonzero amplitude when computing integer orders. This just changes the series bookkeeping. In particular denote the rescaled order-two exterior coefficient by $p$ when $d=1$.

### If $d<1$

At $j=1+d$ the earlier integer terms do not contribute. Before amplitude rescaling put $p=P_*/g\ne0$. The equations are
$$
 \theta b+\lambda c=p,\qquad E_1 b=3p/2,\qquad E_2 c=p .
$$
Thus $E_1 E_2-3\theta E_2/2-\lambda E_1=0$. For $a=2d$ or $2d+3/2$ this expression is respectively $3d(d+1)^2(2d+3)/2$ or $3(d+3)(d+1)^2(2d+3)/2$. Neither is zero.

### If $d>1$

At order two no exterior term enters. For transparency use $b=-(2a+3),c=2a+1$, $(i,j)=N_1^{-1}3(Pc,Qb)/2$, $S=\theta b+\lambda c$, $T=\theta b j+\lambda c i$, $V_*=2(i+j)S+Q b^2+P c^2$. The order-two potential requires $S_2=\theta b_2+\lambda c_2=3V_*/4-T$. The order-two mixed force entry is $L_*=-3(S_2+T)/2+15V_*/8$. The two mixed equations give
$$
 \begin{aligned}
 E_1(2)b_2&=-L_*+3Si/2+3b(\theta(i+j)+Q b)/2,\\
 E_2(2)c_2&=-L_*+3Sj/2+3c(\lambda(i+j)+P c)/2.
 \end{aligned}
$$
Eliminating yields
$$
 (2a+1)^2(6a^2+22a+19)P+(2a+3)^2(6a^2+2a-1)Q=0.                 \tag{5}
$$

This is impossible. Let $S_1,S_2',S_3$ here be the elementary symmetric functions of the three slopes. Their cubic gives
$$
 Q=S_1\theta+S_3\lambda,\qquad P=(S_2'\lambda+\theta)/S_3 .
$$
Writing $t$ as in (3), the slopes are $1/(ih)$ and $(\pm1-iht)/(t\pm ih)$. Set $z=h^2,\ G=t^2,\ q=\rho-1$. Thus $0<z<1,\ 1<G<3,\ q>0$. Directly from the slopes,
$$
 \begin{aligned}
 P/(i\lambda)&=h[3+zG+2G-\rho(G+z)]/(1+zG)=:P_0,\\
 -Q/(i\lambda)&=[\rho(G+z+2z(1+G))-1-zG]/[h(G+z)]=:Q_0>0.
 \end{aligned}
$$
Now $Q_0>(1+2q)P_0$. Indeed after multiplying the difference by $h(G+z)(1+zG)$ we get
$$
 (G-1)(1-z)^3+q(1-z)^2(G+3z-2Gz)+2q^2 z(G+z)^2>0 ,
$$
where $G+3z-2Gz$ is positive at both ends of $0\le z\le1$. The ratio of the first to the second coefficient of (5) is strictly below $1+2q$. In fact the second coefficient times $1+2q$ minus the first equals
$$
                 4(a+1)(4a^3+6a^2-3a-3)/a>0
$$
for $a>2$. This contradicts (5) whether or not $P_0$ is positive.

### The coinciding orders at $d=1$

Now $a=2$ or $7/2$, and $\rho=10/7$ or $44/35$ respectively. The order-two and order-three equations, including the exterior terms, are tested by [check_star_series.py](check_star_series.py). We specify the elimination and the bounds so that the calculation is reproducible.

First use the matrix of (3), called $D$ here, and the equation
$$
             \rho(\operatorname{tr}D)^2-(1+\rho)^2\det D=0 .
$$
Take the remainder in $y$ modulo $(y+1)^2-8k^3(y-1)$ to obtain $A(k)y+B(k)=0$ with coprime coefficients. Substitute $y=-B/A$ into the quadratic and multiply by $A^2$. For both values of $\rho$ the result has degree 17 in $k$ with precisely one real root above one. The script checks this by exact real-root counting and isolates the root to absolute width at most $10^{-110}$. Recover $h$ by taking the positive square root of
$$
 \frac{D_{22}-l}{l-D_{11}},\qquad l=\operatorname{tr}D/(1+\rho).
$$
The sign of the imaginary entry in (3) is immaterial since the two choices are conjugate. The resulting $k$ lie in $(1.045,1.046)$ and $(1.024,1.025)$ respectively.

Write $i_1=[U]_1$, $b_1=[B_*]_1=-(2a+3)$ after amplitude rescaling, and $\psi=i_1+\zeta b_1$. At order two the forcing on $(C,V)$ is $-p(1,\zeta)/2$. At order three only the first component of that forcing is needed. It is $3p\psi/4$. The scaled exterior potential divided by $g$ contributes $p$ at two and $-p\psi/2$ at three. These follow by expanding the exterior squared lengths, whose first relative corrections are $i_1+(q_i/p_i)b_1$. In particular the $w^2$ term is two orders down in the exterior squares, and the scaled exterior column has no change through order one. There is no minus-component force through order three.

The script uses (4) with ordinary truncated power series. At each order it solves $M_j$ first and $N_j$ second. At order three the diagonal entries are not needed since the moment $\sum\phi_i$ vanishes. The potential at two is affine in $p$ and independent of $\zeta$. With that value of $p$ determined, the order-three potential is affine in $\zeta$. The script uses evaluations at zero and one to solve each equation, with denominators bounded away from zero. To see the latter affinity directly, order-two diagonal coefficients depend affinely on $\zeta$, the order-two mixed ones are independent of it, and at order three an order-two coefficient occurs at most linearly. Full force and potential coefficients at these orders are obtained by multiplying series and expanding $H_i^{-\nu}$ using $H_i (H_i^{-\nu})'=-\nu H_i' H_i^{-\nu}$.

The recovered number $\zeta$ must satisfy
$$
 \sum m_i c_i(q_i/p_i-\zeta)=0 .
$$
Set $V_i=m_i^2(q_i/p_i-\zeta)^2/p_i$ using the explicit labels following (3). Squaring twice gives the necessary condition $(V_1+V_2-V_3)^2-4V_1V_2=0$. Rectangular complex enclosures, with integer endpoints in units of $10^{-140}$ rounded outwards, give real parts of this expression in $(134379,134380)$ and $(2175228,2175229)$ respectively. These are enclosures in the given normalization, independent of any assumption about the realizability of the other equations. This last contradiction excludes the shrinking triangle.

## Replay

Use Python with SymPy to run [check_star_fast.py](check_star_fast.py) and [check_star_series.py](check_star_series.py). [check_star_norm.py](check_star_norm.py) uses the standard library alone. The first checks the local eliminations, the second isolates the two algebraic candidates and propagates rational enclosures, and the last proves the sign calculation used to reduce to (3).
