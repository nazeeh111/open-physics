# Two adjacent maximal poles on a spatial four-body distance curve

Suppose a spatial collision-free positive-mass four-body motion has constant scalar inertia, and its signed distances have a one-dimensional complex algebraic closure. Normalize a point at infinity by one maximal pole. Suppose only $14,24$ remain nonzero after normalization. Thus the two maximal edges share body 4.

**Proposition.** This configuration of poles requires
$$
       m_1=m_2\qquad\text{or}\qquad
       m_3=\frac{(m_1m_2)^{3/2}}{(m_1+m_2)^2}.
$$
In particular two adjacent maximal poles are excluded outside finitely many explicit algebraic hypersurfaces in the masses. No assertion is made that either exceptional condition suffices.

Use gravity one by a change of time unit and put
$$
 m=m_1+m_2,\quad T=m+m_3,\quad M=T+m_4,\quad
 a=m_1/m,\quad b=m_2/m,\quad d=m/T,
 \qquad \mu_1=mab,\quad\mu_2=d m_3,\quad\mu_3=T m_4/M.
$$
Let $u=q_2-q_1$, let $v$ be body 3 relative to the center of 12, and let $w$ be body 4 relative to the center of 123. Define
$$
 P=u^2,\quad Y=v^2,\quad W=w^2,\quad H=u\cdot v,\quad
 X=u\cdot w,\quad V=v\cdot w,\quad l=r_{34}.
$$
Use bilinear products. We have
$$
 \begin{split}
 r_{13}^2&=Y+2bH+b^2P,\qquad r_{23}^2=Y-2aH+a^2P,\\
 Y&=a r_{13}^2+b r_{23}^2-abP,\qquad
 2H=r_{13}^2-r_{23}^2-(b-a)P,\\
 l^2&=W-2dV+d^2Y,\qquad I=\mu_1P+\mu_2Y+\mu_3 W .
 \end{split}                                                     \tag{1}
$$
Write $p=r_{12}^{-3}, f=r_{13}^{-3}, g=r_{23}^{-3}$. The exact relative equations, suppressing just the forces of $14,24$, are
$$
 \begin{split}
 u''&=-\lambda u+Bv+O(z^2),& \lambda&=mp+m_3(bf+ag),& B&=m_3(g-f),\\
 v''&=Cu-\theta v+m_4l^{-3}(w-dv)+O(z^2),&
 C&=Tab(g-f),&\theta&=T(af+bg),\\
 w''&=-\frac{M m_3}{T}l^{-3}(w-dv)+O(z^2).
 \end{split}                                                     \tag{2}
$$
The parameter $z$ is the reciprocal of a maximal length. Orders are normalized by $\nu z=1$.

## Leading frame, signed coefficients and accelerations

Use the finite phase extension, moving frame and notation of [the two-exceptional-length argument](curve-two.md). The normalized vectors $u_*=(zu)_0$ and $w_*=(zw)_0$ are independent null vectors with nonzero pairing $X_{-2}$. The normalized $v_*=(zv)_0$ vanishes. Indeed (1) gives zero leading squares for $u,v,w$, and zero leading pairings of $v$ with both others. The remaining pairing must be nonzero and the orthogonal complement of the resulting plane is nondegenerate of dimension one. This also justifies the frame construction. For any real $j$ the notation $O(z^j)$ means order at least $j$. Subscripts on scalars denote coefficients of the indicated power of $z$.

Use $h=z^\gamma$ and the matrices $S,D$ of that frame. Thus $\gamma\ge0$, $S$ is skew,
$$
     \sigma=(h z'/z)_0,\qquad
     D=(S-\sigma\,\mathrm{Id})(S-(1+\gamma)\sigma\,\mathrm{Id}).
$$
If $\gamma>0$, $S$ and $\sigma$ cannot both vanish. A prime denotes the inertial derivative, so $h$ times one derivative cannot decrease order on vectors or scalars. On a scalar of order $j$, taking $h$ times the derivative multiplies its coefficient at that order by $j\sigma$. The second derivative multiplied by $h^2$ instead uses $j(j-\gamma)\sigma^2$. For a vector of order $-1$, multiplication of its second derivative by $zh^2$ gives limiting vector $D$ applied to its normalized leading vector.

Let $e$ be the largest order of a physical length, strictly greater than zero if any length vanishes. Fixed nonzero potential gives $e\ge0$. The $w$ equation implies $h^2/l^3$ is bounded. If $2\gamma<3e$, the largest terms in the inner acceleration equations must cancel, and $l$ cannot have that largest order. Taking order $2\gamma-3e$ gives
$$
       \widehat f=\widehat g,\qquad
             m\widehat p+m_3\widehat f=0,
$$
where a hat denotes the coefficient of order $-3e$. Thus all three inner lengths vanish with order $e$. Their leading reciprocals $x,y,t$ obey $y^3=t^3=-(m/m_3)x^3$ and
$$
                       m_1m_2 x+m_3(m_1y+m_2t)=0.
$$
After dividing by $x$ the last weighted sum must be negative real. Of the three cube roots of a negative real number only the negative real root has negative real part, and all masses are positive. Cancellation of the imaginary parts therefore requires both ratios to equal the negative real root. This gives the second exceptional mass condition. In the remainder we exclude it and assume $m_1\ne m_2$.

Now every coefficient $h^2/r_{ij}^3$ is bounded. Taking the normalized $v$ equation, $v_*=0$ gives
$$
          (h^2/l^3)_0=0,\qquad (h^2f)_0=(h^2g)_0.
$$
Thus $D w_*=0$ and $D u_*=-(h^2\lambda)_0 u_*$. The plane is nondegenerate. If $2\gamma>3e$, $D$ would annihilate the plane, forcing $S=\sigma=0$ by the skew-matrix observation in the two-exceptional-length argument, contrary to $\gamma>0$. Hence $2\gamma=3e$. If $e>0$, the common leading values of $h^2 f,h^2 g$ must be nonzero, or only 12 could give a pole of the potential. Edge 12 must also vanish to the same order since two nonzero reciprocals with the same cube cannot cancel with positive weights. Then $(h^2\lambda)_0\ne0$ by the same exceptional-mass computation. Thus $\sigma\ne0$ and
$$
                 (h^2\lambda)_0=-(1+s)(1+\gamma+s)\sigma^2,
                       \qquad s\in\{1,1+\gamma\}.                \tag{3}
$$
Indeed $w_*$ is the kernel eigenvector of $D$ with skew eigenvalue $s\sigma$. The restriction of $D$ to the other null line has the indicated eigenvalue by the skew plane calculation, or by pairing with $w_*$.

## Estimates for the mixed products

The following estimates are useful also at $e=0$. Suppose the orders of $P,Y,H$ are at least $2r$, with $r>-1$ and $2r<1+2\gamma$, and the inverse cubes scaled by $h^2$ are bounded. In the applications below $r=e$ when $e>0$, and $r$ is the minimum order among the three inner lengths otherwise. Set $b_0=\nu l$ with $b_0>-1$. Equations (1) imply
$$
      W=O(z^{\min(0,2r)}),\qquad V=O(z^{\min(0,2r,2b_0)}).
$$
The last two exponents exceed $-2$. Work in the basis $u,w,n$ with $n$ a unit normal to $u,w$. The determinant of the $u,w$ Gram block has order $-4$, dominated by $-X^2$. Put a dot over a vector for $h$ times one inertial derivative. We have
$$
    \dot u^2=O(z^{2r}),\qquad
    n\cdot\dot u=O(z^r),\quad n\cdot v=O(z^r),\quad
    \dot u\cdot v=O(z^{2r}),\quad u\cdot\dot v=O(z^{2r}).        \tag{4}
$$
For the first estimate differentiate $P$ twice and use (2). The omitted remote terms in $u\cdot h^2u''$ have order at least $1+2\gamma$, greater than $2r$ in the applications. For the projection of $\dot u$ onto $u,w$ the coefficient of $u$ has order at least zero and that of $w$ has order at least $2r+2$, by the two products $\dot u\cdot u,\dot u\cdot w$. The projection of $v$ has strictly positive order in its $u$ coefficient and order at least $2r+2$ in its $w$ coefficient by $H,V$. Squaring the projections gives the two normal estimates. The last two bounds follow by multiplication and differentiation of $H$.

Differentiate $u\cdot v'-u'\cdot v$ once and multiply by $h^2$. By (4) this has order at least $2r$. The weak force term $h^2 m_4 l^{-3}(X-dH)$ has exact order $2\gamma-3b_0-2$, and all other terms on the right have order at least $2r$. Thus
$$
                          2\gamma-3b_0-2\ \ge\ 2r.              \tag{5}
$$

## No vanishing length and no isolated pole of 12

For $e>0$ take $r=e$. The radial equation of 12 gives at order $2e$, after multiplying by $h^3$,
$$
          2e(2e-\gamma)(2e-2\gamma)\sigma^3
              =-2(h^2\lambda)_0 \sigma(4e-2\gamma).                \tag{6}
$$
This follows from $P'''=2u\cdot u'''+6u'\cdot u''$. The off-diagonal coefficient $h^2B$ has positive order, so its terms have higher order by (4). The same is true of the remote derivatives by their explicit Newton form and their unit normalized lengths. The coefficient of $P$ at order $2e$ is nonzero and has been divided out. With $\gamma=3e/2$, (6) gives $(h^2\lambda)_0=e^2\sigma^2/2$, incompatible with (3).

Thus $e=\gamma=0$. Put $\delta=-\nu l\in(0,1)$. Write $\lambda_0,\theta_0$ for the two limits, with $f_0=g_0$. If $\lambda_0\ne0$, the skew matrix has spectrum $0,\pm\sigma$, with $\sigma\ne0$, and
$$
      \lambda_0=-4\sigma^2,\quad
      (zu')_0=-2\sigma u_*,\qquad (zw')_0=0.                       \tag{7}
$$
If $\lambda_0=0$ the plane is killed by $D$, hence $S=\sigma=0$.

If 12 has a pole then 13 and 23 must both be units by $f_0=g_0$ and the potential. We have $\lambda_0=m_3 f_0\ne0$. Take $r=\nu r_{12}\in(-1,0)$. In the radial equation at order $2r$ one now gets $(2r)^2\sigma^2=-4\lambda_0=16\sigma^2$ in place of (6), impossible. There remain only two cases.

## All three inner lengths are units

Take $r=0$. By (5), $\delta\ge2/3$. We have $w''=O(z^{3\delta-1})$. In the case (7), $w'$ has order greater than $-1$. If it has order below one its first term must be on the zero-eigenvalue axis at order zero. But $w\cdot w''=O(z^\delta)$ by (1), and $W''$ has zero constant coefficient. This excludes the nonisotropic axis term. Thus $w'=O(z)$. If $S=\sigma=0$, we need only $w'=o(z^{-1})$.

Write $v=A u+B_* w+\xi n$ using scalar coefficients. The estimates above give $A=o(1),\ B_*=O(z^2),\ \xi=O(1)$. Thus $n\cdot v'=o(1)$ by (4), since the derivative of a bounded scalar has positive order. Also $u\cdot v'=O(1)$ and $w\cdot v'=o(z^{-2})$ by (4) and the bounded differentiated frame. Projecting onto $u,w$ therefore gives $(v')^2=o(1)$. The constant term of $Y''$ in (2) now shows $\theta_0 Y_0=0$. As $\theta_0=T f_0\ne0$, this forces $Y_0=0$.

Put $\zeta=(r_{23}^2/r_{13}^2)_0$, so $\zeta^3=1$. By (1)
$$
          (P/r_{13}^2)_0=\frac{a+b\zeta}{ab}.
$$
Consequently $|p_0/f_0|\le(2ab)^{3/2}<1$ since $|a+b\zeta|\ge1/2$. If $\lambda_0=0$, then $p_0/f_0=-m_3/m$ and $(a+b\zeta)^3$ is positive real, so $\zeta=1$. Indeed if $\zeta$ is nonreal the argument of $a+b\zeta$ lies strictly between zero and the argument of $\zeta$. We get $m_3=m(ab)^{3/2}$, excluded. We may therefore use (7), and also $|\theta_0/\lambda_0|>1$.

We show $(n\cdot u')_0=0$. Differentiate $n\cdot u'$ using (2). The product $n\cdot u''$ has positive order since $B_0=0$. As $n'\cdot u=-n\cdot u'=O(1)$ and $n'\cdot w=O(z)$, the coefficients of $n'$ on $u,w$ have orders at least three and two respectively, with the second equal to $-(n\cdot u')/X+o(z^2)$. Thus $n'\cdot u'=2\sigma(n\cdot u')+o(1)$. Its constant term must vanish. It follows that
$$
      (u'\cdot v)_0=-2\sigma H_0,\qquad
      (u'\cdot v')_0=-4\sigma^2 H_0=\lambda_0 H_0
$$
by projecting onto $u,w$ as in (4). In particular the constant term of the mixed equation is
$$
       (\theta_0-\lambda_0)H_0
                  =\begin{cases}m_4 X_{-2}/L^3,&\delta=2/3,\\
                                 0,&\delta>2/3,\end{cases}          \tag{8}
$$
where $l\sim Lz^{-\delta}$. The left factor $\theta_0-\lambda_0$ is nonzero. If $H_0=Y_0=0$, then $r_{13}^2/r_{23}^2$ tends to $b^2/a^2$, incompatible with equal inverse cubes unless $m_1=m_2$. We have assumed those masses unequal. Hence $\delta=2/3$.

Write $t=2/3$. Then $V_{-2t}=-L^2/(2d)$, $A=O(z^t)$ and $B_*=O(z^2)$. The normal coordinate $\xi$ has order greater than $t/2$. Indeed its constant term vanishes by $Y_0=0$. In the normal component of $v''$ equation (2) gives $\xi''+\theta \xi=O(z^t)$, as follows. Differentiating $n\cdot v'$ gives the additional term $n'\cdot v'=O(z^t)$ by $u\cdot v'=O(1)$ and $w\cdot v'=O(z^{-2t})$ in the coefficients of $n'$ computed above, which gives $O(z^t)$. The difference $n\cdot v'-\xi'=A(n\cdot u')+B_*(n\cdot w')$ also has order at least $t$. A first exponent $0<j\le t/2$ would require $j^2\sigma^2+\theta_0=0$, impossible by $|\theta_0/\lambda_0|>1$. Thus projection gives
$$
                 Y_t=\frac{2H_0 V_{-2t}}{X_{-2}},
             \qquad  Y=O(z^t).                                    \tag{9}
$$
$W''=2(w')^2+2w\cdot w''$ has first possible nonconstant term $-m_3m_4/(\mu_3 L)$ at $t$. Hence $W-W_0=O(z^t)$ and by inertia $P-P_0=O(z^t)$. For $H$ one can use the $v\cdot w$ equation. Its left side $V''$ has order $-2t$, and $v'\cdot w'$ is bounded below that scale, since $v'=O(z^{t-1})$ from the decomposition above and $w'=O(z)$. The terms involving $(\theta+m_4 d/l^3)V$ and $v\cdot w''$ have order at least $-2t$. Hence $CX=O(z^{-2t})$, which gives $C=O(z^t)$. The derivative of $g-f$ with respect to $H$ at the limit is $3 f_0(a/r_{23,0}^2+b/r_{13,0}^2)$, nonzero for positive $a,b$ and $\zeta^3=1$. This proves $H-H_0=O(z^t)$.

Put $S_*=m_3m_4/L$. The order $t$ inertia and potential equations are
$$
 \mu_1 P_t+\mu_2Y_t=S_*/(\sigma^2t^2),\qquad
 \lambda_0\mu_1 P_t+\theta_0\mu_2 Y_t=2 S_*.
$$
The second uses the vanishing derivative with respect to $H$ at $f_0=g_0$. Together they require $(\theta_0-\lambda_0)\mu_2Y_t=11 S_*$. But (8) and (9) give $-S_*$ instead.

## Only 12 is a unit

Now $r_{13},r_{23}$ both have poles. Put $r=-p_1$ where $p_1\in(0,1)$ is their larger pole order. Here $\theta_0=0$, $\lambda_0=m p_0\ne0$ and we use (7). Inequality (5) gives $3\delta-2\ge-2p_1$. We first show $Y$ and $W$ are bounded, including if $\delta$ is small. This detail avoids any assumption on the unscaled orientation of the centers.

Suppose $Y$ has pole order $y>0$. Then $W$ has the same order by inertia. Put $q=\max(y,2\delta)<2$. We have $V=O(z^{-q})$, $u\cdot w'=o(z^{-2})$ and $w\cdot w'=O(z^{-y})$. The right side of (2) gives $w\cdot w''=O(z^{3\delta-q})+O(z)$, strictly above order $-y$. Hence $w'^2=O(z^{-y})$ by the $W''$ identity. Projecting on $u,w$ gives $(n\cdot w')^2=O(z^{-y})$. Here and below $P$ is a unit. We also need $v\cdot w'=O(z^{-q})$. For its plane part use
$$
   v=A u+B_* w+\xi n,\qquad
   A=O(z^{2-q})+O(z^{4-y-2p_1}),\qquad B_*=O(z^{2-2p_1}).
$$
These follow by inverting the $u,w$ Gram block. In particular $A=O(z^{2-q})$. In its normal part the possible extra term of $\xi^2$ beyond order $-y$ is from $VH/X$, giving the bound $\xi^2=O(z^{-q})$. Hence the claimed estimate for $v\cdot w'$. Now $(w'^2)'=2w'\cdot w''$ has order strictly above $-y$ by (2), so $w'^2$ also has order strictly above $-y$ by (7). This contradicts the order of $W''$. Thus $Y,W$ are bounded. We then have
$$
 V\sim-\frac{L^2}{2d} z^{-2\delta},\quad
 H\sim H_{-2p_1} z^{-2p_1},\qquad
     r_{13}^2\sim 2bH,\quad r_{23}^2\sim -2aH                      \tag{10}
$$
with $H_{-2p_1}\ne0$. Both lengths therefore have the same pole order $p_1$ and the leading coefficients of $f,g$ differ. In particular $B,C,\theta=O(z^{3p_1})$ and $C$ has exact order $3p_1$.

The following bounds also apply if $\delta\le1/3$, when the frame acceleration of $w$ need not be bounded. Equation (2) gives $W''=O(1)$ and $w\cdot w''=O(z^\delta)$, hence $w'^2=O(1)$ and $n\cdot w'=O(1)$. Since $u'^2=O(1)$ by its equation and (10), $n\cdot u'=O(1)$. The plane projection of $u'$ is $(-2\sigma+o(1))u+O(z^2)w$. The normal coordinate $\xi$ of $v$ has order at least $\min(0,1-p_1-\delta)$ by (10). This is greater than $-2p_1$. Consequently $u'\cdot v\sim-2\sigma H$ and $u\cdot v'\sim(2-2p_1)\sigma H$.

Next $v\cdot w'=o(z^{-2\delta})$ by its plane and normal components. Thus $v'\cdot w=O(z^{-2\delta})$, and $(v')^2=O(1)$ by the equation for $Y''$ and (10). The normal coefficient of $v'$ has order at least $\min(0,1-p_1-\delta)$ by its two plane pairings. We get
$$
            u'\cdot v'\sim-2\sigma(u\cdot v').
$$
Differentiate $u\cdot v'$ and apply (2). The term $CP-\theta H$ has positive order, and $u\cdot(w-dv)$ is asymptotic to $X$. Comparing with the preceding nonzero coefficients gives
$$
      -2p_1=3\delta-2,\qquad
      (2-2p_1)^2\sigma^2 H_{-2p_1}=m_4 X_{-2}/L^3 .               \tag{11}
$$
This gives $2-2p_1-2\delta=\delta>0$. All the normal coefficients of $v,v'$ are therefore bounded. In addition $w'\cdot v'=o(z^{-2\delta})$, since the $u$ coefficient in the projection of $w'$ is $O(z^2)$, and its $w$ coefficient is $o(1)$. Substituting in $V''$ shows that the sole term capable of giving its pole is $CX$. Therefore
$$
   -2\delta=3p_1-2,\qquad
       4\delta^2\sigma^2 V_{-2\delta}=C_{3p_1} X_{-2}.
$$
It follows that $p_1=\delta=2/5$. Define
$$
 S_*=\frac{m_3m_4}{L},\qquad
 T_*=\left[\frac{m_1m_3}{r_{13}}+\frac{m_2m_3}{r_{23}}\right]_\delta.
$$
The opposite real ratio of the leading squares in (10) gives $T_*\ne0$, and $\mu_2 C_{3p_1}H_{-2p_1}=-T_*/2$ by (10). Comparing the two coefficient equations and using $\mu_2=d m_3$ gives
$$
                           S_*/T_*=(3\delta)^2/(4\delta^2)=9/4.
$$

Independently, the exterior force $R$ in $u''=-m r_{12}^{-3}u+R$ satisfies
$$
   \mu_1 u\cdot R\sim-T_* z^\delta/2,\qquad
   \mu_1 u'\cdot R\sim\sigma T_* z^\delta.
$$
The first follows by (10), the second from $u'\cdot v\sim-2\sigma H$. The scalar radial equation is
$$
 \mu_1(P'''-2m(1/r_{12})')=2\mu_1(u\cdot R)'+4\mu_1 u'\cdot R.
$$
The leading factor multiplying a correction of $P$ of order $j$ on its left is $\mu_1 \sigma^3 j(j^2-4)$. Hence $P-P_0$ has order $\delta$ and $\mu_1\sigma^2\delta(\delta^2-4)P_\delta=(4-\delta)T_*$. Potential conservation instead gives $S_*+T_*=-2\mu_1\sigma^2P_\delta$, forcing
$$
          S_*/T_*=-\frac{2(4-\delta)}{\delta(\delta^2-4)}-1=59/16.
$$
The two ratios differ. This excludes the last case.
