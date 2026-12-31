# Three-dimensional distance closures for four spatial bodies

Use the notation and assumptions of [the dimension bound](adjacent-boundary.md). This is a further necessary condition, and all limits here are complex algebraic limits.

**Claim.** If the signed distance closure has dimension three, every irreducible component of its hyperplane section at infinity is a two-dimensional quadric obtained by setting exactly two homogeneous lengths to zero in the inertia equation at infinity.

Indeed take the projective closure $Y\subset\mathbb P^6$ in length coordinates $[r:t]$. Its section at $t=0$ has pure dimension two. The cleared potential requires at least one homogeneous zero. At least three zeros would leave dimension at most one by the inertia equation. With two zeros the remaining four squared lengths satisfy a single weighted sum of zero. This is an irreducible projective quadric surface, and any surface contained in it is the whole quadric. It remains to exclude one zero at the generic point of a surface.

## Normalization at a single zero

Suppose only the homogeneous length 12 vanishes. Use $z$ for the homogenizing coordinate after setting one of the other lengths to one. Choose an algebraic arc lifting a generic point of the surface to initial data, as in the proof of the dimension bound. Positions after multiplying by $z$ may be kept finite by an initial complex rotation and a finite base change. To see this, form the Gram matrix of the three normalized relative vectors from their lengths. At a generic point of any such surface it contains a nondegenerate plane spanned by the 12 vector and at least one other relative vector, as verified below. Realize this plane in fixed coordinates by Gram factorization with nonvanishing denominators after a finite base change. The third vector has bounded projection into the plane and its remaining coordinate is the square root of a bounded Gram expression. This preserves all scalar identities and gives meromorphic initial velocities. We may assume full rank on the generic arc if it occurs on the orbit. If the orbit has generic rank two, the same procedure extends the isometry of nondegenerate planes to the ambient three-dimensional space.

Write $X_i=zq_i$, and let
$$
 u=X_2-X_1,\quad W_j=X_j-(m_1X_1+m_2X_2)/m,\quad
 m=m_1+m_2,\quad \alpha=m_2/m,\quad \beta=m_1/m,\quad j=3,4.
$$
Set $s_{ij}=(X_i-X_j)^2$ and $l_{ij}=z r_{ij}^{\rm physical}$ with their signed branches. For the five remaining edges $e\ne12$ define
$$
 F=\sum_{e\ne12}w_e/l_e,\qquad
 B=\frac{w_{12}}{U},\qquad r=r_{12}^{\rm physical}
             =\frac{B}{1-zF/U}.
$$
A subscript $*$ denotes the initial limit. In particular $u_*^2=0$. The quantities
$$
 a_j=W_{j,*}^2=\beta s_{1j,*}+\alpha s_{2j,*},
 \qquad b_j=2u_*\cdot W_{j,*}=s_{1j,*}-s_{2j,*}
$$
are independent linear coordinates on the squared-distance inertia hyperplane at infinity before projectivization. The fifth coordinate $s_{34,*}$ is fixed by that hyperplane. Squaring from the signed root space is a finite map. Thus an exceptional set of dimension at most one in this projective three-space cannot contain our surface. At least one $b_j$ is nonzero since $b_3=b_4=0$ defines a line. This gives the nondegenerate plane used above.

Use time $\tau$ with physical time $t_{\rm phys}=h\tau$, choosing $h=z^\gamma$ with the least rational $\gamma\ge0$ bounding the initial $X_i'$. As in the dimension argument $h=1$ or at least one leading $X_i'$ is nonzero. The relative equations are
$$
 \begin{split}
 u''&=h^2(-m u/r^3+z^3 R),\\
 R&=\sum_{j=3,4}m_j
       \left(\frac{W_j-\beta u}{l_{2j}^{3}}
                       -\frac{W_j+\alpha u}{l_{1j}^{3}}\right),\\
 W_j''&=O(h^2z^3).
 \end{split}
$$
All coefficients are analytic at the limiting initial data in the normalized variables, since $r$ has been eliminated and the five remaining lengths are units. The actual equation for each $W_j''$ has only external forces. The scalar identity $(u^2)'''=2u\cdot u'''+6u'\cdot u''$ and $u^2=z^2r^2$ give exactly
$$
 \left(\frac{r^2-B^2}{z}\right)'''
   =h^2\left[-\frac{2m}{w_{12}}F'
                      +2u\cdot R'+6u'\cdot R\right].              \tag{1}
$$
Use $1/r=(U-zF)/w_{12}$ for the internal force. In the limit $(r^2-B^2)/z\to 2B^3 F_0/w_{12}$. The limit is analytic near the initial time. For this step, the arc consists of exact local solutions of all the scalar identities, since the Newton derivatives of all orders vanish on the ordinary phase closure.

## Bounded normalized velocities

First let $h=1$. Write $\omega^2=m/B^3$. The leading $W_j$ are affine, and $u_0$ solves $u_0''=-\omega^2 u_0$ with identically zero square. The two coefficient vectors in the cosine and sine solution are null and mutually orthogonal, so they are proportional. Thus
$$
       u_0=A(\eta)u_*,\qquad
       A(\eta)=c\eta+d/\eta,\qquad c+d=1,\qquad
       \eta=\exp(i\omega\tau).
$$
Leading quantities in the following calculation are written without their zero subscripts. Equation (1) becomes
$$
 \frac{2B^3}{w_{12}}(F'''+\omega^2F')=2u\cdot R'+6u'\cdot R.   \tag{2}
$$
This is an identity over the algebraic extension of $\mathbb C(\tau,\eta)$ generated by the five square roots, with derivation $\partial_\tau+i\omega\eta\partial_\eta$. Indeed the exponential is transcendental over $\mathbb C(\tau)$, as is seen by comparing exponential growth along an imaginary ray in any proposed polynomial relation.

At $\tau=0$, now treating $\eta$ as a separate variable, the four crossing squared lengths are
$$
          s_{1j}=a_j+\alpha b_j A(\eta),\qquad
          s_{2j}=a_j-\beta b_j A(\eta).
$$
For an index $j$ with $a_jb_j\ne0$, these have two distinct finite nonzero targets for $A$, namely $-a_j/(\alpha b_j)$ and $a_j/(\beta b_j)$. Each target occurs at some $\eta\ne0$. Such a $j$ exists on a generic point of any surface, since losing both requires two independent equations. A crossing with $a_k b_k=0$ cannot share one of these targets. A target is shared only if $a_3/b_3$ and $a_4/b_4$ have one of a finite list of fixed ratios. In a shared target the two squared lengths at $\tau=0$ are proportional polynomials in $A$, but their ratio is free. In fact one may still independently scale $(a_3,b_3)$ and $(a_4,b_4)$. Thus requiring in addition that their squared-length ratio equal the corresponding squared weight ratio cuts the projective dimension to at most one. We can exclude such points from the generic point of the surface. Also $s_{34}$ is independent of $\eta$ and nonzero at the initial data.

Pick one target above and an irreducible divisor through a corresponding point $(0,\eta_*)$ in the zero locus of its squared length on $\mathbb A^1\times\mathbb G_m$. The derivation is transverse at the generic point of the divisor. Indeed a defining irreducible polynomial $D$ other than $\eta$, if dividing its own derivative, would have derivative a constant times $D$ by degree. Comparing powers of $\eta$ gives polynomial coefficient functions solving $f'=(\text{constant})f$. They must be constant and only one power of $\eta$ can occur. This gives no divisor on the stated set.

Each vanishing squared length on this divisor has order one or two, since its Laurent expression is affine in $A$ and has nonzero coefficient at the chosen point. If two vanish on the divisor then their ratios of constant to linear coefficient in $A$ agree identically as functions of $\tau$. Thus they are proportional with a multiplier rational in $\tau$ and a unit at zero. They have the same order. Their combined reciprocal contribution has nonzero leading coefficient, since cancellation would require their ratio to be the squared weight ratio and this was excluded at $\tau=0$.

For a simple zero, the pole order of $F'''$ is $7/2$ and the order of the right side of (2) is at most $5/2$. This is impossible. For a double zero, the target must be a constant critical value of $A$ along the divisor. Indeed $A_\eta$ vanishes along it, so both $c,d$ are nonzero and $\eta$ is constant there. To compute leading coefficients take a local parameter $\xi$ with $\xi'=1$, for instance $(i\omega)^{-1}\log(\eta/\eta_*)$. Set $\delta=\alpha$ for edge $1j$ and $\delta=-\beta$ for edge $2j$. The squared length is $a_j(\tau)+\delta b_j(\tau)A$, where $a_j(\tau)=W_j^2$, $b_j(\tau)=2u_*\cdot W_j$. Its leading coefficient at the double zero is
$$
          s_e\sim S_e\xi^2,\qquad
          S_e=-\delta b_j(\tau) A(\eta_*)\omega^2/2.
$$
Here $a_j(\tau)+\delta b_j(\tau) A(\eta_*)$ vanishes identically. Use the signed root $\sqrt{S_e}$ of the leading coefficient. The contributions at order $\xi^{-4}$ from this edge to the left and right sides of (2) respectively are
$$
        -\frac{12B^3w_e}{w_{12}\sqrt{S_e}},\qquad
        -\frac{3\sigma_e b_j(\tau) A(\eta_*)}{S_e^{3/2}},
        \qquad
        \sigma_{1j}=-m_j,\quad \sigma_{2j}=m_j .
$$
They come from the third derivative of $\xi^{-1}$ and the first derivative of $\xi^{-3}$, respectively. Substituting $S_e$ and $m\delta w_e/w_{12}=-\sigma_e$, the left coefficient is twice the right one for every such edge. Their sums cannot vanish by the preceding noncancellation. This contradicts (2) also in the double-root case.

The argument just used the open conditions on $a_j,b_j$ and the ratios at any shared target. They continue to hold in a sufficiently small neighborhood of the chosen initial data.

## Unbounded normalized velocities

Suppose $h\to0$. The limiting positions are affine lines. Equation (1) gives $F_0'''=0$, so $F_0$ is constant by boundedness at infinity along these lines. Partition the varying remaining squared lengths into groups by equality after normalization to one at zero. Each group must have
$$
                         \sum_{e\in J}w_e/l_{e,*}=0 .             \tag{3}
$$
Indeed nonsquare polynomials of degree at most two are proportional if they belong to the same square class. For nonconstant squares the reciprocal is rational with a simple pole, and a pole can be shared only within the same group. This proves (3) by separation into square classes.

If there are two groups they each have at least two members, and one has exactly two. On the affine cone in the five signed coordinates the two independent reciprocal conditions on disjoint sets leave dimension at most three before imposing inertia. The inertia is nonconstant on every such component because one can scale the two-member group freely and its weighted square sum is nonzero. The reason is that (3) fixes a negative real ratio of the two lengths and all weights are positive. Thus the projective dimension is at most one.

If there is one varying group $J$, the inertia condition gives $\sum_{e\in J}w_e s_{e,*}=0$. A group of size two cannot obey both this and (3), and a group of size four would leave a singleton of nonzero square. For a group of size three its two equations are independent. Its square equation is an irreducible quadric cone, and the reciprocal equation is not identically zero there, by approaching a single zero with the other two nonzero. The two complementary coordinates have zero weighted square sum separately. The projective dimension is again at most one.

If no group varies, all squared distances along the affine lines are constant. By centering, the direction vectors are totally isotropic, hence multiples of one null vector. As in the local argument this vector would be orthogonal to the span of the limiting position differences. That span contains a nondegenerate plane and so has no nonzero null vector in its orthogonal complement. Therefore the leading velocities vanish, violating the normalization.

Only a single group of all five edges can remain. At a generic point of this exceptional surface the limiting positions have full rank. Here are the details. Put $p=b_3/2,\ q=b_4/2,\ a=a_3,\ b=a_4,\ d=W_{3,*}\cdot W_{4,*}$. Inertia gives
$$
         2d=(m+m_4)a/m_4+(m+m_3)b/m_3 .
$$
Rank loss would impose $-p^2 b+2pqd-q^2 a=0$. This is irreducible in $a,b,p,q$, since it is linear in $a,b$ with coprime coefficients in $p,q$. The two linear factors other than $p,q$ are relatively prime because $(m+m_4)(m+m_3)>m_3m_4$. On that irreducible locus (3) for all five edges is not an identity for any signs. Set $s_{34}=0$, $b=-m_3a/m_4$, $p=q$ with $a,p$ generic so that the four other lengths are nonzero. Approaching this point makes the single reciprocal dominate, for every sign choice. By the finite projection to squared lengths, simultaneous rank loss and the five-edge cancellation would therefore leave dimension at most one.

Write the full-rank affine lines in this last case as $X_*+\tau V$ in centered matrix form. Their Gram matrix is a common scalar polynomial multiple of the initial Gram matrix by the assumed grouping, including the identically null edge. Full rank supplies an invertible basis of three initial relative vectors. On that basis the velocity map is $D$ with $D+D^\mathsf T$ and $D^\mathsf T D$ scalar matrices, by comparison of coefficients. Its skew part has square a scalar matrix. In dimension three a skew matrix has a kernel, hence this square is zero. Then the image of the skew matrix is totally isotropic, of dimension at most one, whereas a nonzero skew matrix has rank at least two. Thus $D=\lambda\,\mathrm{Id}$ and $V=\lambda X_*$ with $\lambda\ne0$.

## Removing the rapid common scaling

Return to physical time and instead normalize positions by $Y_i=zh q_i$. Initially
$$
                Y(0)=h(X_*+o(1)),\qquad
                \dot Y(0)=\lambda X_*+o(1).
$$
Take $z>0$ along the local parameter branch and choose a unit complex direction $\theta$ with $\lambda\theta=|\lambda|$. On the ray of physical times $\theta s$ for $0\le s\le s_0$, where $s_0$ is fixed and sufficiently small, the normalized solution exists and satisfies
$$
              Y(\theta s)=(h+|\lambda|s)X_*+
                    o(h+s)+O\bigl(s^2(h+s)\bigr).                 \tag{4}
$$
For a direct bound, assume a small fixed relative error around the main term, measured in any Hermitian norm relative to $h+s$. Every remaining length then has modulus comparable to $h+s$, since each limiting square is nonzero. Use the remaining signed roots for $Y$ in $F$ and replace $z$ by $zh$ in the eliminated expression for $r$. Its denominator differs from one by $O(zh/(h+s))=O(z)$. The binary acceleration is bounded by a constant times $h+s$, and the exterior accelerations by a constant times $(zh)^3/(h+s)^2$, also $O(h+s)$. Two integrations give (4), improving the assumed relative error for small $s_0$ and then small $z$. This proves continuation by the analytic ordinary differential equations and continuity. The eliminated equations are legitimate because the original solution germs satisfy the potential and length identities. Their analytic continuations preserve those identities.

On this fixed small ray, the accelerations differ from the constant-coefficient binary operator applied to $Y$ by $O(z(h+s))$, uniformly by the same bounds. Thus the motions and their first derivatives converge to the binary linear system with zero initial positions and velocities $\lambda X_*$. In the limit at physical time $t$ this gives
$$
       u(t)=\lambda\frac{\sin(\omega t)}{\omega}u_*,
       \qquad W_j(t)=\lambda t\,W_{j,*}.
$$
Fix a sufficiently small, nonzero such $t$. After dividing the limiting positions by the common nonzero scalar $\lambda t$, the data are arbitrarily close to $X_*$. Hence they meet the open conditions used for (2). The normalized velocities are now bounded. The equations near this new initial time are analytic uniformly in the normalization $zh$ tending to zero. Taking the limit of (1) there gives precisely (2), already contradicted. This exhausts the unbounded-velocity case and proves the claim.
