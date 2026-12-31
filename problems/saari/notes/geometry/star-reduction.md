# A star of maximal poles reduces to three small algebraic systems

Consider the spatial Newtonian four-body problem for positive masses with a one-dimensional signed distance closure and constant inertia. Work at a pole on the normalization with exactly three maximal edges $14,24,34$. We call $123$ the inner triple. We will use generic masses in the following precise sense. After dividing by one mass, the remaining three mass ratios are algebraically independent over the rationals. This condition holds outside a countable union of proper algebraic sets and implies algebraic independence of the two ratios inside each triple.

This proof uses the valuation, the finite phase extension and the bounded moving frame of [the earlier curve calculation](curve-two.md). The outside body relative to the center of the inner triple is $w$, and the inner positions relative to their own center are $q_i$, $1\le i\le3$. Put $T=m_1+m_2+m_3,\ M=T+m_4,\ \mu=T m_4/M$. Use an orthonormal basis of the inner mass label plane. In detail, the centered map $X$ has columns $\sqrt{m_i}q_i$ on the three original labels and vanishes on $(\sqrt{m_i})$. Restrict it to the orthogonal complement of that constant mode and use real orthonormal coordinates there. For $d_{ij}=e_i/\sqrt{m_i}-e_j/\sqrt{m_j}$ in this plane, $X d_{ij}=q_i-q_j$. Thus
$$
 \begin{split}
        H&=X^\mathsf T X,\quad J=X^\mathsf T X',\qquad Z=(X')^\mathsf T X',
            \quad A=\sum_{i<j\le3}m_i m_j r_{ij}^{-3}d_{ij}d_{ij}^\mathsf T,\\
        X''&=-X A+F,\qquad F=O(z^2),\qquad w''=O(z^2),\\
        I&=\operatorname{tr}H+\mu w^2,\qquad
        U=\operatorname{tr}(HA)+\sum_{i\le3}m_i m_4/r_{i4}.
 \end{split}                                                     \tag{1}
$$
Here $z=1/r_{14}$ and $\nu(z)=1$. The stars on $X_*,w_*$ denote the normalized limiting vectors after multiplication by $z$. The three inner positions at this scale lie on a null line. Indeed their differences are pairwise null and mutually orthogonal. They cannot all coincide by inertia and the nonzero leading outer squares. Also $w_*$ is null and pairs nontrivially with that line. This gives a nondegenerate plane in the limit and justifies a bounded normalized moving frame. None of the three limiting inner positions is zero, since each outer square has a nonzero leading coefficient.

Write $h=z^\gamma$, $\sigma=(h z'/z)_0$ and $S=(h\Omega)_0$ as in the earlier calculation, where $\Omega$ is the skew frame rate. If $\gamma>0$, $\sigma,S$ cannot both vanish. The leading acceleration matrix is
$$
        D=(S-\sigma\,\mathrm{Id})(S-(1+\gamma)\sigma\,\mathrm{Id}),
           \qquad D w_*=0 .
$$
The same notation $O(z^a)$ means order at least $a$, and primes denote inertial differentiation.

## Scaled Gram equations

Let $e$ and $r$ be the largest and smallest orders of the three inner lengths. We have $e\ge0$ by the nonzero potential, and $r>-1$ by the choice of maximal edges. Put $t=3e/2$. Then $\gamma\le t$, because otherwise $D$ kills the nondegenerate plane of $X_*,w_*$, so $S=\sigma=0$ contrary to $\gamma>0$. Let $s=(z^t z'/z)_0$. Thus $s=\sigma$ for $\gamma=t$, and $s=0$ if $\gamma<t$.

Define
$$
     G=(z^{-2r}H)_0,\quad L=(z^{2t}A)_0,\quad
     B=(z^{t-2r}J)_0,\quad N=(z^{2t-2r}Z)_0 .
$$
The matrices $G,L$ are well defined and nonzero. The scaled symmetric part of $J$ is bounded by differentiating $H$. The scaled $Z$ is bounded by differentiating $H$ twice and applying (1). Unless $L$ is scalar, the skew part of the scaled $J$ is bounded too. Indeed the equation
$$
 Z'=-A J-J^\mathsf T A+F^\mathsf T X'+(X')^\mathsf T F
$$
multiplied by $z^{3t-2r}$ has bounded left side and vanishing exterior terms of order at least $1+3t-2r-\gamma>0$. The commutator of a nonscalar symmetric two-by-two matrix with a nonzero skew matrix is nonzero. This rules out an unbounded skew part.

If $L$ is scalar and $e>0$, all three leading inner inverse cubes coincide, since the three edge forms are a basis and $\sum m_i m_j d_{ij}d_{ij}^\mathsf T=T\,\mathrm{Id}$. Potential cancellation would require a weighted sum of three cube roots of unity to vanish, impossible for the generic masses. For $e=0$, $L$ scalar requires all lengths units. If $s\ne0$, $J$ is bounded there because its skew derivative is bounded by $J'=Z-HA+X^\mathsf T F$ and differentiation preserves nonzero orders. If $s=0$, $D=S^2$ and the nonzero scalar $L$ is already impossible. In fact $S^2$ kills $w_*$ and would act with a different eigenvalue on a vector not orthogonal to it.

Consequently the following four leading matrices and identities are available in every remaining case.
$$
 \begin{split}
       2rs G&= B+B^\mathsf T,\\
       (2r-t)s B&=N-G L,\\
       (2r-2t)s N&=-L B-B^\mathsf T L.
 \end{split}                                                     \tag{2}
$$
These are obtained by taking the first coefficients in the exact equations (1). If $s\ne0$, taking traces yields
$$
       (2r-t)\big[\operatorname{tr}(G L)
                     +r(r-t)s^2\operatorname{tr}G\big]=0.         \tag{3}
$$
In this case $\gamma=t$ and $D X_*=-X_*L$. Because the null inner line is invariant and pairs nontrivially with the null kernel vector $w_*$, one eigenvalue of $L$ is
$$
       \lambda=-(1+\xi)(1+t+\xi)s^2,
                  \qquad \xi\in\{1,1+t\}.                       \tag{4}
$$
The formula follows by pairing with $w_*$, whose skew eigenvalue is $\xi s$. When $s=0$ instead, $L$ is singular. For $\gamma<t$ we have $X_*L=0$. For $\gamma=t$, symmetry of $D=S^2$ and the nonzero pairing again give $X_*L=0$.

## Excluding small physical lengths

Suppose $e>0$. The maximum must occur at least twice by constancy of $U$. If $r<e$, exactly two inner reciprocals have maximal pole order, and their leading terms have a negative real ratio. The matrix $L$ is invertible since it is a sum of two nonzero multiples of independent edge forms. Thus $s\ne0$. The remaining third square is the only nonzero leading entry among the three inner squared lengths at scale $z^{-2r}$. We get $\operatorname{tr} G\ne0$ and $\operatorname{tr}(GL)=0$. Further, $G$ does not commute with $L$. Indeed for the two edge directions $d_1,d_2$ with vanishing squares, $d_i^\mathsf T G d_i=0$ and $d_1^\mathsf T G d_2\ne0$. Writing $L=a_1d_1d_1^\mathsf T+a_2d_2d_2^\mathsf T$, commutation would give $a_1|d_1|^2=a_2|d_2|^2$, impossible by the negative real ratio. This excludes $2r=t$ by (2). Equation (3) leaves $r=0$, since $r<t$. But $L$ has distinct eigenvalues, as it is a nonzero complex multiple of a real symmetric matrix of negative determinant. With $r=0$ the first and third equations in (2) give zero diagonal entries of $B,N$ in an orthonormal eigenbasis of $L$. The second gives zero diagonal entries of $G$ as well, contradicting its nonzero trace.

Let $r=e>0$. Denote the three nonzero leading inner reciprocals by $x,y,q$ on edges $12,13,23$ respectively. In particular
$$
      m_1m_2x+m_1m_3y+m_2m_3q=0,\qquad
      \operatorname{tr}(GL)=0.                                   \tag{5}
$$
The following elementary generic-mass tests use only the preceding linear relation. Their exact polynomial checks are in the accompanying script. Normalize $x=1$ and determine $q$ from (5).

1. If $\det L=0$, neither $\operatorname{tr}L$ nor $\det G$ vanishes.
2. If $\operatorname{tr} G=0$, then $\det L\ne0$ and $(\operatorname{tr} L)^2/\det L$ is nonreal.

For the first test use the resultants of the numerator of $\det L$ with the two other numerators in $y$. Their nonvanishing at one rational mass triple suffices for nonvanishing at algebraically independent ratios. For the second, $\operatorname{tr}G=0$ has no real $y$ by the positive weights and $T\operatorname{tr}G=m_1m_2/x^2+m_1m_3/y^2+m_2m_3/q^2$. The resultant eliminating $y$ from this quartic and $J\det L-(\operatorname{tr}L)^2$ has degree four and nonzero discriminant in $J$. If a value were real the conjugate $y$ would give the same value and hence a multiple root. A single rational specialization with the full degrees certifies the two polynomial nonvanishings.

If $s=0$, then $L$ is singular and commutes with $G$. Test 1 gives a nonzero trace of $L$. Its two distinct eigenvalues and $\operatorname{tr}(GL)=0$ force $G$ singular, contrary to Test 1. If $s\ne0$, (3) forces $\operatorname{tr}G=0$. Test 2 gives distinct eigenvalues of $L$, and one eigenvalue divided by $s^2$ is nonreal by (4).

This last situation is impossible in (2). In an orthonormal eigenbasis of $L$ with eigenvalues $\lambda_i$, consider the position and $z^t/s$ times velocity of each mode. The leading block of mutual products between modes $i,j$ after scaling by $z^{-2r}$ satisfies
$$
        2r\,B_{ij}^*=D_i B_{ij}^*+B_{ij}^*D_j^\mathsf T,\qquad
        D_i=\begin{pmatrix}0&1\\-\lambda_i/s^2&t\end{pmatrix}.
$$
This is simply (2) on the two modes, with $B_{ij}^*$ made from $G,B/s,B^\mathsf T/s,N/s^2$. For a nonzero block, $2r$ must be a sum of eigenvalues of $D_i,D_j$, by triangularizing them. For the real ratio in (4) both roots are real of opposite sign. For the nonreal ratio neither root is real. No mixed block can be nonzero. Neither can a diagonal block. The sum of the two distinct roots of either mode is $t\ne2r$ and a repeated summand would require $\lambda_i/s^2=r(t-r)>0$, impossible. This contradicts $G\ne0$ and excludes $e>0$.

## Excluding internal weak poles

Now $e=\gamma=t=0$. Suppose $r<0$. For exactly one weak pole, the two units make $L$ invertible. Equation (3) would give $\operatorname{tr}G=0$, impossible with a single leading square. For two weak poles, suppose the sole unit is $12$. Then $s=0$ since the isolated body 3 has nonzero limiting inner position and $D$ would act on the entire inner line by the nonzero eigenvalue in (4). Also $S=0$ since $D$ annihilates the nondegenerate plane.

Set $u=q_2-q_1$ and $v$ the displacement of 3 from the center of 12. We have $u_*=0$ by $X_*L=0$. Both weak poles must have the same order and equal leading squares. Indeed $G$ commutes with $L$ by (2). In the mass-orthogonal $u,v$ basis its first square vanishes and therefore so does its mixed entry. Write the common pole order $p=-r\in(0,1)$. The equations are
$$
      u''=-\omega^2 u+o(1)\,u+O(z^{3p})v+O(z^2),\qquad
      v''=O(z^{3p})(u,v)+O(z^2),\qquad
      w''=O(z^2)
$$
with $\omega^2\ne0$. Differentiation of any nonzero scalar strictly increases order since $s=0$. The Gram entries of $u,u'$ are bounded with limiting Gram matrix $\operatorname{diag}((u^2)_0,\omega^2(u^2)_0)$. The entries for $v,v'$ are $O(z^{-2p})$. These estimates also follow from (2) and the first two scalar equations.

The four products of $u,u'$ with $v,v'$ are $O(z^p)$. To check this, the vector of four products satisfies a first-order linear system whose limiting homogeneous part is the product rule for a harmonic oscillator and a free particle. Its four eigenvalues are $\pm\sqrt{-\omega^2}$ with multiplicities, so the limiting matrix is invertible. The inhomogeneous part is $O(z^p)$ by the two Gram estimates and the $O(z^2)$ remote forces. Any lower leading order would contradict strict order increase on differentiation. The same argument gives products of $u,u'$ with $w,w'$ of order at least $-2+3p$, using $v,v',w,w'=O(z^{-1})$.

Project $v,w$ onto the nondegenerate plane of $u,u'$ and its normal. The normal coefficient of $v$ has order $-p$ by its square. As $v\cdot w$ has order $-2$, its normal product with $w$ must have that order by the preceding mixed bounds. Thus the normal coefficient of $w$ has order $-2+p$. Its square dominates the plane square, of order at least $-4+6p$. Consequently $w^2$ has order $-4+2p$, contrary to $w^2=O(z^{-2p})$ from inertia. This rules out $r<0$.

## The remaining three inner units

We have $e=r=\gamma=t=0$. The matrices $H,J,Z$ are bounded with limits $G,B,N$. The matrix $B$ is skew, $G L=N$ is symmetric and $L B=B L$. Thus $G$ commutes with $L$ and either $L$ is scalar or $B=0$. We claim $s\ne0$. Otherwise $L$ is singular and the trace $\operatorname{tr}(GL)=U\ne0$ excludes a nilpotent $L$, since the commuting matrices of a two-dimensional nonscalar nilpotent are polynomials in it. Choose an orthonormal eigenbasis with $X_*=(u_*,0)$, and eigenvalues $0,\theta\ne0$. Write the actual columns as $u,v$. The following elementary projection argument would force $N_{22}=0$, contradicting $\operatorname{tr}N=U$.

Here is the argument, which also works for $s\ne0$ whenever $L$ is diagonalizable and nonscalar. In an orthonormal eigenbasis the second column has $v_*=0$ while $u_*,w_*$ span a nondegenerate plane. The products $v\cdot u,v'\cdot u$ are bounded by $G,B$. The products $v\cdot w,v'\cdot w$ have order strictly above $-2$. Thus the projections of $v,v'$ onto $u,w$ have squares of positive order by inverting their Gram matrix. Write $v=\alpha u+\beta w+\xi n$ with $n$ the unit normal. One has $\alpha=o(1)$, $\beta=O(z^2)$ and $\xi=O(1)$. Further $n\cdot u'=O(1)$, since $u'^2$ and the square of its plane projection are bounded by using $u\cdot u'=O(1)$ and $w\cdot u'=O(z^{-2})$. Hence $n\cdot v'=\alpha n\cdot u'+\beta n\cdot w'+\xi'=o(1)$. This proves $N_{22}=0$.

Therefore $s\ne0$ and $\lambda=-4s^2$ is an eigenvalue of $L$ corresponding to the nonzero leading inner position line. If $L$ is nonscalar and has two distinct eigenvalues, the projection argument gives $\theta G_{22}=0$ in its eigenbasis. Thus $L$ or $G$ is singular. If $L$ is nonscalar with a double eigenvalue, the leading label coefficient vector spanning the row space of $X_*$ is an isotropic eigenvector. Write $L=\lambda\,\mathrm{Id}+R$ with $R^2=0,\ R\ne0$. Commutation makes $G$ a combination of $\mathrm{Id}$ and $R$. The normal projection below excludes this defective case.

### Shape equations

For the computations it is convenient to use the unweighted relative basis $u=q_2-q_1,\ v=q_3-q_1$ and its Gram matrix. In this basis the force matrix $L$ is replaced by a similar matrix, and the Gram matrix $G$ by its congruence in the same coordinates. Normalize the first length to one by a complex similarity. Put $x=1/r_{13}$ and $y=1/r_{23}$ in the normalized coordinates. Then
$$
 \begin{split}
 G&=\begin{pmatrix}1&(1+x^{-2}-y^{-2})/2\\
 (1+x^{-2}-y^{-2})/2&x^{-2}\end{pmatrix},\\
 L&=\begin{pmatrix}m_1+m_2+m_3 y^3&m_2(1-y^3)\\
                    m_3(x^3-y^3)&(m_1+m_3)x^3+m_2 y^3\end{pmatrix}.
 \end{split}
$$
Commutation in the orthonormal basis is $G L=L^\mathsf T G$ here. Thus the three remaining shape systems have either
$$
 x^3=y^3=1,\qquad
 \det G=0\ \text{and}\ G L=L^\mathsf T G,\qquad
 \det L=0\ \text{and}\ G L=L^\mathsf T G .
$$
The next calculation treats the defective eigenvalue separately.

## Exclusion of all three systems at algebraically independent mass ratios

First dispose of the defective matrix mentioned above. In the original orthonormal label space choose a vector $e_2$ in the kernel of the row of $X_*$ and $e_1$ with $X_*e_1\ne0$. Put $u=X e_1,\ v=X e_2$. Here $e_1,e_2$ need not be orthogonal. The projection argument gives $(v'^2)_0=0$. Also $w'=O(z^2)$. In fact $w''=O(z^2)$ and its leading frame eigenvalues for differentiation are $0,\pm s$, since $\gamma=0$ and $D$ kills $w_*$. The order of $w'$ is greater than $-1$ since $w_*$ is on the eigenline of $S$ with eigenvalue $s$. A first term below order two could occur only on the axis at order zero or on the opposite null line at order one. The former contradicts $(w^2)''=2w'^2+2w\cdot w''$ at order zero, and the latter contradicts $(w^2)'=2w\cdot w'$ there.

In this argument the endomorphism $L$ has $e_2$ as an eigenvector. The coefficient of $u$ in $u''$ tends to $-\lambda$ and the remaining leading term is a multiple of $v$. Let $n$ denote the unit normal to $u,w$. When $L$ is scalar, or $(v^2)_0=0$, we have $(n\cdot u'')_0=0$. In the defective case $(v^2)_0=0$ because $N_{22}=0$ in the chosen basis and $L e_2=\lambda e_2$. Since $n'\cdot u=-n\cdot u'=O(1)$ and $n'\cdot w=O(z^2)$, the same Gram projection gives $n'\cdot u'=2s\, n\cdot u'+o(1)$. The constant term of $(n\cdot u')'$ therefore implies $(n\cdot u')_0=0$. We get
$$
                     (u'\cdot v)_0=-2s(u\cdot v)_0 .
$$
For nonscalar $L$ this forces $(u\cdot v)_0=0$ since $B=0$. In the defective case we also have $(v^2)_0=0$, so $G$ annihilates $e_2$. In this case the kernel of $L-\lambda\,\mathrm{Id}$ is an isotropic line, equal to the kernel of the leading row. Therefore $G$ has trace zero and $\operatorname{tr}(GL)=0$, impossible. This avoids any defective-root test in computation.

### First corrections

Use the direct basis $u=q_2-q_1,\ v=q_3-q_1$ of the shape equations. Relabel the inner bodies to ensure $u_*\ne0$. Rescale lengths and time to normalize the limiting $r_{12}$ to one, and multiply $z$ by a nonzero scalar so that $(u\cdot w)_{-2}=1$. These complex changes preserve the homogeneous Newton identities. Put $c=(1,\tau)$ where $\tau=(v\cdot w)_{-2}$, so $c L=\lambda c$. Let
$$
    p_1=-\frac{m_2+m_3\tau}{T},\qquad p_2=p_1+1,\quad p_3=p_1+\tau,
     \qquad b_i^2=\frac1{-2p_i},\quad
     S_*=\sum_{i=1}^3 m_i b_i .
$$
All $p_i$ are nonzero. Here $b_i$ is the coefficient of $z$ in $1/r_{i4}$. Define
$$
            Q=c^\mathsf T (b_2^3-b_1^3,\ b_3^3-b_1^3).
$$
The leading term of $X^\mathsf T F$ in the direct basis is $m_4 z Q$, because the outer force on body $i$ is $m_4(w-q_i)/r_{i4}^3$ before forming the differences. The leading terms of $X'$ and $X$ have ratio $-2s$ and thus the leading term of $(X')^\mathsf T F$ is $-2s m_4 z Q$. The center equation gives $(w^2)''=-m_4 S_* z/\mu+o(z)$ since $w'=O(z^2)$.

For a possible first nonconstant coefficient of the inner Gram system at order $0<j\le1$, let $K,D_1,D_2$ denote the coefficient matrices of $H,J/s,Z/s^2$ in the new basis. At $j=1$ multiply them all by $s^2/m_4$. Write $G,L$ for their limiting shape and force matrices above, $B_0$ for the limiting $J/s$, and $L_K$ for the linearization of the force matrix in the direction $K$. In particular $L_K$ uses $\delta r^{-3}=-3r^{-5}\delta(r^2)/2$. With $\epsilon=0$ for $j<1$ and $\epsilon=1$ for $j=1$ the equations are
$$
 \begin{split}
 j K &=D_1+D_1^\mathsf T,\\
 j D_1 &= D_2-(K L+G L_K)/s^2+\epsilon Q,\\
 j D_2 &=-(L^\mathsf T D_1+D_1^\mathsf T L+
                    L_K^\mathsf T B_0+B_0^\mathsf T L_K)/s^2
                     -2\epsilon(Q+Q^\mathsf T).
 \end{split}                                                       \tag{7}
$$
They follow by differentiation in the indicated basis. We use the constant $s$, not the variable $z'/z$, and the leading coefficient rule for the first nonconstant terms. Thus no correction of the clock enters these equations.

Write $a,b,c_3$ for the three variations of the squared lengths $12,13,23$ in $K$. Inertia and potential give
$$
 \frac{m_1m_2a+m_1m_3 b+m_2m_3 c_3}{T}=\epsilon S_*,\qquad
 m_1m_2 a+m_1m_3x^3 b+m_2m_3 y^3 c_3=2s^2\epsilon S_*.          \tag{8}
$$
At order one these equations are required even if the coefficient is zero, provided no lower correction occurs. In the orthonormal basis their left sides are $\operatorname{tr}K$ and $\operatorname{tr}(KL)$.

### Scalar force

Here $x^3=y^3=1$. The kernel vector $(-\tau,1)^\mathsf T$ of $c$ is null for $G$ by the projection argument. Hence $\tau$ is one of at most two algebraic numbers depending only on the two phases, independent of the masses. Also $B_0$ is fixed over those constants. Indeed it is skew, and $(B_0)_{12}=2(G_{12}-\tau)$ by the displayed projection identity.

For any fixed rational $j\in(0,1)$ the homogeneous system (7) is invertible at the generic masses. It suffices to specialize $m_1=1,\ m_2=m_3=0$, since all entries are rational over algebraic numbers and regular at this specialization. Here $L=\mathrm{Id}$, $s^2=-1/4$, and $L_K$ is diagonal with entries $-3a/2,-3x^5 b/2$. Each diagonal equation is the radial variation of a free binary with leading factor $j(j^2-4)$, so $a=b=0$. Equivalently this follows by eliminating the two diagonal entries of $D_1,D_2$ for each index in (7). The linearized force is now zero and the product system for the two remaining harmonic vectors has only exponents $0,\pm4$. Thus no coefficient below order one is possible.

At order one (8) now gives $S_*=0$ because $2s^2=-T/2$. This equation is impossible for generic masses for any fixed algebraic $\tau$. Indeed the product over the eight sign choices of the sum $\sum m_i b_i$ is a rational function of the masses. It is not identically zero. To see this set $m_3=0$ with a generic positive ratio $m_2/m_1$. Then $p_1,p_2$ have opposite signs, $p_3\ne0$, and cancellation is impossible.

### Collinear inner shape with nonscalar force

Suppose $\det G=0$ and $L$ is nonscalar. By the preceding projection argument the row $c$ is determined by $G$. In fact $\operatorname{tr}(GL)\ne0$ and the second eigenvector of $L$ is killed by $G$, so $G=c^\mathsf T c$. Equivalently the two signed inner lengths are $\pm\tau$ and $\pm(\tau-1)$ up to the first length. Write $f=x^3=\pm\tau^{-3}$ and $g=y^3=\pm(\tau-1)^{-3}$. The row equation is
$$
  m_1\tau(f-1)+m_2(1-\tau)(1-g)+m_3\tau(1-\tau)(f-g)=0.          \tag{9}
$$
This is a nonzero linear relation in projective masses unless $L$ is scalar, which is already treated. Thus $\tau$ is transcendental and, after (9) is imposed, one projective mass parameter is still transcendental over $\mathbb Q(\tau)$. Otherwise the two mass ratios would have transcendence degree less than two.

Put $\theta=\operatorname{tr} L-\lambda$. The ratio $\theta/\lambda$ is transcendental. To see this specialize the remaining free parameter to $m_3=0$, so $m_1/m_2=(\tau-1)(1-g)/(\tau(f-1))$. Then $\theta/\lambda=(m_1 f+m_2 g)/(m_1+m_2)$ is nonconstant in $\tau$. It tends to zero at infinity but is not identically zero because $(\tau-1)f+fg-\tau g$ is not identically zero. Thus it could not have been algebraic at the generic point.

Use orthonormal eigenvectors in (7) for $L=\operatorname{diag}(\lambda,\theta)$ and $G=\operatorname{diag}(P,0)$, $P\ne0$. The leading skew part $B_0$ is zero. At $0<j<1$, (8) requires both diagonal entries of $K$ to vanish. Write $K_{12}=k$. Since the squared length of every edge $d$ at the limit is $P d_1^2$, linearization gives $P(L_K)_{12}=-3\theta k$. Eliminating the off-diagonal entries of $D_1,D_2$ from (7) then requires
$$
   \big[j^4+(4t_1-8)j^2+16(1-t_1)(2t_1+1)\big]k=0,\qquad
               t_1=\theta/\lambda .
$$
The bracket is nonzero by transcendence. Hence $K=0$, and then (7) gives $D_1=D_2=0$. At order one the $22$ equations give $(1-16 t_1)K_{22}=0$ since $Q$ has second row zero in this basis. Now (8) again requires $S_*=0$. The product over signs is not identically zero on (9), by specializing to $m_3=0$ as before. The ratio $m_1/m_2$ there is nonconstant and cannot have cube $-1$, which cancellation of the two nonzero terms would require. Also $p_3$ is generically nonzero there because $f\ne g$ as rational functions. This rules out the collinear branch.

### Singular force, nonsingular inner shape

Suppose $\det L=0$ and $\det G\ne0$. Put $P=1/x,\ R=1/y,\ f=P^{-3},\ g=R^{-3},\ h_*=(1+P^2-R^2)/2$. The two shape equations are linear in the three masses, with coefficient rows
$$
              (f,g,fg),\qquad
        (h_*(f-1),(1-h_*)(1-g),(h_*-P^2)(f-g)).
$$
They are independent. If proportional, compare their three coordinate ratios to get
$$
    h_*(R^3-P^3)=R^3-1,\qquad
    P^2(R^3-P^3)^2=(R^3-1)^2.
$$
For $P^3\ne R^3$ this gives $\det G=0$. Otherwise $P^3=R^3=1$ and $L$ is scalar invertible. Hence the projective mass vector is the cross product of those rows, and $P,R$ are algebraically independent over the rationals. We may take that cross product as the mass vector since common scaling is immaterial. Here $\lambda=\operatorname{tr} L$, $B_0=0$, $s^2=-\lambda/4$, and $c$ is the first row of $L$ divided by its first entry. This entry is generically nonzero by the computation below.

To exclude an earlier correction, work first in an orthonormal eigenbasis. By (8) both diagonal variations in $K$ vanish. The first diagonal equations in (7) then give $(G L_K)_{11}=0$. Back in the direct basis, this means $e^\mathsf T G L_K e=0$ for a nonzero eigenvector $e$ of $L$ of eigenvalue $\lambda$. Take $e$ to be the first column of $L$. This equation and the two homogeneous equations (8) form three linear conditions on the three entries of $K$. Their determinant is nonzero at $P=2,\ R=4$, and hence at the generic point. As before $K=0$ forces both remaining matrices zero.

It remains to test $j=1$. In the direct basis solve the ten equations (7) for the ten entries of the symmetric $K,D_2$ and arbitrary $D_1$. The right side is linear in $b_i$, since $b_i^2=-1/(2p_i)$ is rational. The matrix is invertible at the same specialization, hence generically. Either residual of (8) now has the form $\sum R_i b_i$ with rational functions $R_i$ of $P,R$. For such a sum to vanish, writing $t_i=R_i^2 b_i^2$ would give
$$
                   2(t_1t_2+t_2t_3+t_3t_1)-t_1^2-t_2^2-t_3^2=0 .
$$
Both residuals give a nonzero value at the same specialization. These are tests of rational functions for nonidentity. The specialized cross product need not be a physical mass triple. The exact rational replay is in [check_star.py](check_star.py), which verifies all denominators used at this specialization and the three linear systems.

Thus all three unit cases are excluded. Together with the preceding scaled argument, **a generic mass vector in the stated sense cannot support a star of maximal poles on a spatial four-body distance curve**. The exclusions concern this pole pattern only.
