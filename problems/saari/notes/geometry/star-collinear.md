# A nonscalar collinear limit at a star pole

For clarity, the common inputs here are the unit projection and coefficient equations of [the star reduction](star-reduction.md), valid without genericity, the [finite velocity argument at real rank at least two](../two-modes.md) and [the two-vector frame](curve-two.md). The two independent leading vectors at this pole already give the required nonzero Gram minor. No algebraic independence of masses is used.

Use [the maximal-star reduction](star-reduction.md) in the branch where the three inner signed lengths are units. Assume the limiting Gram matrix $G$ on the inner mass plane has rank one and the limiting force matrix $L$ is nonscalar. We exclude this branch for arbitrary positive masses.

## Real invariants

The defective case is already excluded in the reduction. In the orthonormal eigenbasis of $L$ put $L=\operatorname{diag}(\lambda,\theta)$ with $\lambda=-4s^2$ on the leading inner line, $s=(z'/z)_0\ne0$. Then $G=\operatorname{diag}(P,0)$ with $\lambda P=U>0$. We have
$$
       \mathcal J=U|\mathbf L|^2=U^3/\lambda,\qquad
       \lambda>0,\quad P>0 .                                      \tag{1}
$$
Indeed the projection in [the unit angular argument](equal-star.md) applies here. The first column $u$ and the exterior center displacement $w$ have bounded squares and pairing of order $-2$. The second column $v$ has zero leading term at order $-1$, and its limiting square and limiting velocity square are both zero. The normal components of $v,v'$ tend to zero by the projection in the reduction. The same holds for the normal component of $u'$ by differentiating the moving normal, since $u''$ has limiting force coefficient $-\lambda$ on $u$ and vanishing coefficient on $v$. Each cross product defining momentum is then $o(z^{-1})$ and the center contribution vanishes. A constant vector with negative order in this frame could only have order $-1$, by the skew eigenvalues $0,\pm s$. The limit is axial and its sole nonvanishing contribution is $\pm 2isP$ from $u\times u'$. Thus $|\mathbf L|^2=\lambda P^2\ne0$, proving (1).

Let $p_i$ be the three centered scalar labels of the first unit eigenvector, so $\sum m_i p_i^2=1$. Every inner signed length is $\pm\sqrt P(p_j-p_i)$ and the leading exterior squares are a common nonzero multiple of the $p_i$. All $p_i$ and differences $p_j-p_i$ are nonzero. We first prove that
$$
                 \theta/\lambda\in\mathbb R
            \quad\Longrightarrow\quad p_i\in\mathbb R\ \text{for all }i.       \tag{2}
$$

## A real frequency ratio

If the first eigenvector has nonzero imaginary part, write it in a real orthonormal basis of the centered plane as $(c,i h)$ with $c,h>0,\ c^2-h^2=1$. For each of the three edges write $(X_e,Y_e)$ for its real label difference functional in these coordinates and put
$$
 t_e=c X_e+i h Y_e,\quad
 Z_e=c^2 X_e^2+h^2 Y_e^2,\quad
 l_e=X_e^2+Y_e^2,\quad
 a_e=\epsilon_e m_i m_j/Z_e^2 ,
$$
where the signed length is $\epsilon_e\sqrt P\,t_e$ with a fixed orientation per edge.

The function $\sum\epsilon_e m_i m_j/t_e$ is real at the limiting vector by (1). It is stationary under variation $(c,h)=(\cosh u,\sinh u)$ there since the vector is an eigenvector of $L$ and the variation preserves its square. The imaginary parts of the function and derivative give
$$
                   \sum a_e Y_e Z_e=\sum a_e Y_e l_e=0 .
$$
Indeed the imaginary part is $-h\sum\epsilon_e m_i m_j Y_e/Z_e$ and $d Z_e/du=2ch l_e$. If $\theta/\lambda$ is real then so is $\operatorname{tr}L$. With $b_e=a_e Y_e l_e$ and $x_e=X_e^2/l_e$ the imaginary part of $\sum\epsilon_e m_i m_j l_e/t_e^3$ gives the last of the three relations
$$
 \sum b_e=0,\qquad\sum b_e x_e=0,\qquad
 \sum b_e\,\frac{h^2-(4h^2+3)x_e}{h^2+x_e}=0 .
$$
Three distinct $x_e$ would force every $b_e=0$. Indeed after removal of a constant the last rational function is a nonzero multiple of $1/(h^2+x_e)$, so the three rows are independent by clearing the denominator. All three $x_e$ cannot be equal, since there are at most two real unoriented lines with a given squared normalized first projection. Thus exactly two agree, and the remaining edge has $Y_e=0$.

Name the latter edge $12$. Orient the other two from 1 and 2 to 3. Their second components agree and are nonzero, and their first components are opposite. Hence their squared norms are equal, so $1/m_1+1/m_3=1/m_2+1/m_3$ and $m_1=m_2$. The relation $\sum b_e=0$ forces the orientation signs on these two edges to be opposite. By positive real scaling and reversal of the axis take masses $1,1,k$ and scalar positions $-1/2,1/2,i y$ before centering, with $y$ nonzero real. The signed lengths are $\epsilon_{12}$ and $\epsilon(1/2\pm i y)$. Their centered scalar inertia is $1/2-2k y^2/(2+k)>0$. In these units put $D=1/4+y^2$. The eigenvalue equation on the two displacements gives
$$
 \lambda=-(2+k)\epsilon/D^2,\qquad
 \lambda=2\epsilon_{12}+2k\epsilon(1/4-y^2)/D^2 .
$$
The first forces $\epsilon=-1$. Thus $\epsilon_{12}D^2=1+k-kD>0$ by the inertia bound. It follows that $D=1$ by $(D-1)(D+1+k)=0$. Now all three signed inverse cubes agree, contrary to the nonscalar hypothesis. This proves (2).

## Real labels and the absence of a resonance

For real labels order the three scalar positions and scale their consecutive gaps to $1,t$ with $t>0$, with masses $m_1,m_2,m_3$ in order. Write $A=\pm1,B=\pm t^{-3},C=\pm(1+t)^{-3}$ for the respective signed inverse cubes of the two gaps and the full span. If just one of $A,B$ is negative the equation on that gap gives a negative eigenvalue. For instance $\lambda=(m_1+m_2)A+m_3((1+t)C-tB)$ is negative if $A<0<B$. For both neighbors positive we have $\theta>\lambda$, since
$$
             \theta-\lambda=m_3 t(B-C)+m_1(A-C)/t .
$$
If both are negative then $C>0$ and $\lambda\le(m_1+m_3)C$ from the equation on the full span. Moreover $t(1+(1+t)^3/t^3)>7$ and likewise on replacing $t$ by $1/t$, by $2t+3/t\ge2\sqrt6$. Hence $\theta/\lambda<-6$.

At a first inner correction of order $0<j<1$ the homogeneous equations (7)–(8) of the reduction force both diagonal variations to vanish. A nonzero mixed variation needs
$$
             j^4+(4q-8)j^2+16(1-q)(2q+1)=0,\qquad q=\theta/\lambda .
$$
As a quadratic in $q$ it has two real roots, since the constant term $(4-j^2)^2$ is positive and the leading coefficient is negative. By (2) it suffices to test $q>1$ and $q<-6$. The expression is convex in $j^2$ and negative at both endpoints zero and one, a contradiction. If the Gram variation is zero, the mixed and velocity variations vanish as well by (7). At order one the 22 equations imply $(1-16q)K_{22}=0$, so $K_{22}=0$ by (2) and the same ratio bounds. Equations (8) now give
$$
                   S_*=\sum_{i=1}^3 m_i b_i=0,\qquad
                  b_i^2=\text{a common nonzero constant}/p_i .         \tag{3}
$$
For real labels this is impossible. Both signs occur by centering, so after a common rescaling there is a single term on one of two perpendicular axes.

## Nonreal labels and the cancellation polynomial

Pass to center-free coordinates $0,1,t$ before centering, by a possibly complex common scaling. A real $t$ would give real original labels, since a multiple of a real centered vector of bilinear norm one has real multiplier. We may thus assume $t$ is nonreal. Fix a cyclic orientation of the three edges. Up to relabeling and a common sign either the three orientation signs coincide or exactly one differs. Normalize the signed lengths of $12,13,23$ to $1,\epsilon t,\epsilon(1-t)$ with $\epsilon=\pm1$. Scale the masses to $x,y,1$, $x,y>0$ without changing the shape condition. The scalar eigenvector condition (9) of the reduction becomes
$$
 E(t)=x(\epsilon-t^3)(1-t)^2
       -y(\epsilon-(1-t)^3)t^2+\epsilon((1-t)^3-t^3)=0.       \tag{4}
$$
When $\epsilon=-1$, $t^2-t+1$ divides $E$, and gives the scalar-force shapes, which have been excluded here. The values at $0,1$ have signs $-,+$ while the leading term is $-(x+y)t^5$. There is a real root in each of $(-\infty,0),(0,1),(1,\infty)$. This exhausts the degree.

For $\epsilon=1$ put
$$
 X=-(y+t),\qquad Y=x+1-t,\qquad Z=(x+y)t-y .
$$
The centered coordinates are proportional to $X,Y,Z$. Squaring (3) twice after clearing the roots gives
$$
          S(t)=(x^2YZ+y^2XZ-XY)^2-4x^2y^2XYZ^2=0.              \tag{5}
$$
The same nonreal number must solve (4) and (5). It and its conjugate are common roots. Also
$$
       J_*=\frac{(xy+x/t+y/(1-t))^3}{x+y+1/t^2+1/(1-t)^2}       \tag{6}
$$
must be real and positive. This is (1) in the new shape coordinates. The scaling of the masses contributes only a positive factor and the common complex length scaling cancels.

## Cover of the positive mass region

Here are the full algebraic verification steps, implemented by [check_star_collinear.py](check_star_collinear.py) using only Python integers and rational arithmetic.

1. Let $D(x,y)=\operatorname{Res}_t(E,S)$. It has total degree at most $4+5\cdot8=44$ by multihomogeneity of the resultant. The leading degrees in $t$ really are five and four on positive masses. In particular the leading coefficient of $S$ is $((x^2+y^2)(x+y)+1)^2-4x^2 y^2(x+y)^2>0$. Evaluate at every pair of integers from 1 through 45 by integer pseudodivision and recover the coefficients by Newton forward differences. This proves an identity of polynomials. The result is symmetric in $x,y$.
2. Homogenize to degree 44 in masses $m_1,m_2,m_3$, assuming $m_1\ge m_2$ by symmetry. Scale the smallest mass to one. In descending order the masses are now $1+v+u,1+v,1$ with $u,v\ge0$. There are three chambers according to the rank of $m_3$. Expand the homogeneous polynomial in $u,v$.
3. In each chamber a polynomial with nonnegative coefficients and positive constant term has no zero on the closed finite quadrant. Where that test fails, split one coordinate $t$ by $t=s/(2+s)$ and $t=1+2s$ for $s\ge0$, clearing the denominator to degree 44. The left transformation is evaluated by reversing the coefficients, Taylor shifting by one, reversing back and multiplying coefficient $i$ by $2^{44-i}$. The right transformation is a Taylor shift followed by multiplication by $2^i$. These are the two halves of the interval for $t/(1+t)$. Alternate coordinates, beginning with $v$. The split endpoint is covered on the right. At depth 50 only one rectangle survives, in the chamber $(m_3,m_1,m_2)$ in descending order. Its exact dyadic address is printed and checked in the script.
4. Transform the rectangle back to $x,y$. Simple outward enclosures give $0.9782112<x<0.9782114$ and $0.8858645<y<0.8858647$. The calculation uses the full box. In the Euclidean algorithm on (4) and (5), the leading coefficients through the quadratic remainder stay separated from zero. Thus a possible common nonreal root in the upper half-plane must be the upper root of this quadratic. Evaluate it and (6) by rectangular interval arithmetic, rounding endpoints outwards in units of $10^{-140}$. The resulting enclosure has $\operatorname{Re}J_*<-1/2$ and $\operatorname{Im}J_*>1$. The conjugate root fails (6) as well.

This excludes every way (3) can hold here. The argument concerns only the collinear limit with nonscalar force. It imposes no collinearity condition on the original motion.
