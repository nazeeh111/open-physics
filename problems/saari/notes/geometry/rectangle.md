# A rank-two matching at infinity is impossible

Fix a four-body constant-inertia motion in three dimensions with positive masses and one-dimensional algebraic closure of its signed distances. At a pole write $z$ for the reciprocal of any length of maximal pole order, with $\operatorname{ord} z=1$. Suppose the only nonzero normalized lengths belong to a matching, say $12,34$.

**Claim.** The limiting normalized Gram matrix cannot have rank two. The [full-rank matching argument](matching.md) treats rank three. Rank one is impossible since the two relative vectors along the matching have nonzero squares and are orthogonal, by the vanishing of all four crossing squares.

## Rectangle and modes

The leading normalized vectors on the two maximal edges have squares $s,t$ respectively. They are orthogonal, and the difference of their geometric midpoints is orthogonal to both, of square $-(s+t)/4$. These identities follow by subtracting the four zero crossing squares. Rank two therefore forces $s+t=0$. In particular $m_1m_2=m_3m_4$ by constant inertia. Normalize the masses and time units to
$$
 (m_1,m_2,m_3,m_4)=(1,ab,a,b),\qquad a,b>0,\qquad G=1.
$$
This is a product array, with labels $1=(0,0),3=(1,0),4=(0,1),2=(1,1)$. For a first binary variable take the values $\sqrt a,-1/\sqrt a$, and for a second take $\sqrt b,-1/\sqrt b$. The two variables and their product, each divided by $\sqrt{(1+a)(1+b)}$, form an orthonormal basis of the centered mass labels. Let $x,y,v$ be the three vector coefficients of the positions in this basis. Inertia is
$$
 I=P+Q+Z,\qquad P=x^2,\quad Q=y^2,\quad Z=v^2 .
$$
All products use the complex bilinear metric unless an ordinary modulus is indicated. The four crossing squares are
$$
 \begin{array}{ll}
 r_{13}^2=A(x+\sqrt b\,v)^2,&
 r_{24}^2=A(x-v/\sqrt b)^2,\\
 r_{14}^2=B(y+\sqrt a\,v)^2,&
 r_{23}^2=B(y-v/\sqrt a)^2,
 \end{array}
 \quad A=\frac{1+a}{a(1+b)},\qquad B=\frac{1+b}{b(1+a)} .
 \tag{1}
$$
Use the bounded frame of the [two-zero calculation](curve-two.md). Write $x_*,y_*,v_*$ for the leading vectors after multiplication by $z$. The midpoint relation makes $v_*=0$. Thus $x_*,y_*$ are independent null vectors with nonzero pairing. Write
$$
 H=x\cdot v,\quad K=y\cdot v,\qquad T=x\cdot y\sim T_* z^{-2}.
$$

Let $h=z^\gamma$, $\sigma=(h z'/z)_0$, $S=(h\Omega)_0$, where primes denote physical derivatives, using the skew connection $\Omega$ on vector entries. Here $\gamma$ is the maximum of zero and the pole orders of $z'/z$ and $\Omega$. Thus $h$ times one derivative preserves order bounds, and if $\gamma>0$ at least one of $S,\sigma$ is nonzero. For a vector of order at least $-1$ the leading normalized acceleration after multiplication by $zh^2$ equals $D$ applied to its leading normalized position, where
$$
 D=(S-\sigma)(S-(1+\gamma)\sigma).
$$

The projected equations are
$$
 x''=-Lx-pv+F_x,\qquad
 y''=-My-qv+F_y,\qquad
 v''=-px-qy-Nv+F_v ,
 \tag{2}
$$
with all three distant forces $F$ of order at least two, including after differentiation and multiplication by $h$. In detail, for $f=r_{13}^{-3}, g=r_{24}^{-3}$,
$$
 L=Aa(f+b^2g),\qquad p=Aa\sqrt b(f-bg).
$$
Interchange $a,b$, $A,B$ and the edge pairs for $M,q$. Finally
$$
 N=L+M+(\sqrt b-1/\sqrt b)p+(\sqrt a-1/\sqrt a)q .
$$
The four crossing inverse cubes multiplied by $h^2$ are bounded. Otherwise take the highest pole among the scaled coefficients. At that order the equations on $x_*,y_*,v_*=0$ require all four leading entries in $L,M,p,q$ to vanish, impossible since these are independent linear coordinates. The $v$ equation now gives $(h^2p)_0=(h^2q)_0=0$. Denote $(h^2L)_0=\lambda$, $(h^2M)_0=\mu$. Then
$$
 D x_*=-\lambda x_*,\qquad D y_*=-\mu y_* .
$$
The skew matrix $S$ preserves the two null lines. Indeed, writing $S$ as cross product by a vector $u$, one obtains $x_*\cdot D x_*=(u\cdot x_*)^2=0$, and likewise for $y_*$. Its eigenvalues on them are opposite. At least one of $\lambda,\mu$ is nonzero, since otherwise $D$ kills a nondegenerate plane, forcing $S=\sigma=0$, $h=1$, and all reciprocals tending to zero in contradiction with $U>0$.

If $\gamma>0$ then both $\lambda,\mu$ are nonzero. For example, $\lambda\ne0$ makes the scaled leading inverse cubes on $13,24$ have ratio $b>0$. Their corresponding leading reciprocals cannot cancel in the potential because a negative real ratio has negative real cube. The other pair must therefore enter at the same scale. All four lengths vanish with order $2\gamma/3$.

## All four crossing lengths bounded

First suppose both $\lambda,\mu\ne0$. This includes $\gamma>0$ and the case of four units. By (1), the quantities
$$
 C_x=P+Z=\frac{r_{13}^2+b r_{24}^2}{A(1+b)},\qquad
 C_y=Q+Z=\frac{r_{14}^2+a r_{23}^2}{B(1+a)}
 \tag{3}
$$
are bounded. Inertia gives $Z=C_x+C_y-I$, so $P,Q,Z,H,K$ are all bounded.

We record some consequences of projection onto the nondegenerate plane of $x,y$, using $n$ for its unit normal. The inverse of the plane Gram matrix has diagonal entries $O(z^4)$ and off-diagonal entries $O(z^2)$. Thus the plane part of $v$ is $O(z)$ with both coefficients $O(z^2)$, and $\xi=n\cdot v$ is bounded. The vector $h x'$ has square $O(1)$, by differentiating $P$ twice and using (2). Its products with $x,y$ are $O(1),O(z^{-2})$. Hence its two plane coefficients are bounded and $O(z^2)$, respectively, its plane square is bounded, and its normal component is bounded. The same holds for $h y'$ with the roles reversed. Differentiating the orthogonality equations gives $h n'=O(z)$. It follows that the plane part of $h v'$ is $O(z)$ and its normal component tends to zero, since $h\xi'\to0$. In particular $h^2 v''=o(1)$. Pairing the last equation in (2) with $x,y$ gives $h^2p,h^2q=o(z)$ because $T$ has order $-2$. Pairing with $n$ gives
$$
                (\lambda+\mu)\xi_0=0 .                         \tag{4}
$$
These estimates suffice for $\gamma>0$. In this case $P_0=Q_0=I$, $Z_0=-I$, hence $\xi_0\ne0$. If $\sigma=0$ then $D=S^2$ is scalar on the plane so $\lambda=\mu$, contrary to (4). If $\sigma\ne0$, differentiate $P=x^2$ three times:
$$
 P'''=-2L'P-4LP'+2(x\cdot R_x)'+4x'\cdot R_x,
 \qquad R_x=-pv+F_x .
 \tag{5}
$$
Multiplying by $h^3$, the left side has zero constant coefficient, and the right side has the sole nonzero constant $4\gamma\sigma\lambda I$. Here $hx'\cdot v$ is bounded by the preceding projection estimates. This excludes all singular crossing lengths.

We therefore have $h=1$ and all four lengths are units. Put $C=(C_x)_0, E=(C_y)_0$. Since the cubed limiting ratios are $b,a$, respectively,
$$
 \begin{split}
 C&=\frac{a}{1+a} r_{13,0}^2(1+b^{5/3}\epsilon),&
 \lambda&=(1+a)r_{13,0}^{-3},\\
 E&=\frac{b}{1+b} r_{14,0}^2(1+a^{5/3}\eta),&
 \mu&=(1+b)r_{14,0}^{-3},
 \end{split}
$$
with $\epsilon^3=\eta^3=1$. Thus both $C,E$ are nonzero. The limiting potential and inertia read
$$
              U=\lambda C+\mu E,\qquad I=C+E-Z_0 .           \tag{6}
$$

### A bound from positivity

Let $W=\sum_{i<j} m_i m_j$, $M_0=(1+a)(1+b)$. The real orbit gives $IU^2\ge W^3/M_0$. Also
$$
 |C| |\lambda|^{2/3}+|E| |\mu|^{2/3}
 \le B_*:=\frac{a(1+b^{5/3})}{(1+a)^{1/3}}
           +\frac{b(1+a^{5/3})}{(1+b)^{1/3}}
 < W/M_0^{1/3}.
 \tag{7}
$$
Indeed for every positive $x$, $(1+x)^{1/3}(1+x^{5/3})<1+x+x^2$. On putting $x=t^3$ the difference of the cubes is
$$
 2t^3-3t^5+6t^6-3t^8+7t^9-3t^{10}+6t^{12}-3t^{13}+2t^{15}.
$$
For $0<t\le1$ group $2t^3-3t^5+t^6\ge0$ and the remaining terms in the positive groups $5t^6-3t^8$, $7t^9-3t^{10}$, $6t^{12}-3t^{13}$, $2t^{15}$. The other half follows by reciprocation. Multiply the inequality for $b$ by $a$, that for $a$ by $b$, and add. In particular $|\lambda|=|\mu|=U/I$ is impossible by (6) and (7).

If $\sigma=0$, or if $\lambda=\mu$, then $\lambda=\mu\ne0$, (4) gives $Z_0=0$, and (6) contradicts (7). In the remaining case $\sigma\ne0$, write
$$
 (zx')_0=\sigma j x_*,\quad (zy')_0=\sigma k y_*,\quad
 j+k=-2,\quad \lambda=-\sigma^2j^2,\quad\mu=-\sigma^2 k^2.
 \tag{8}
$$

### The normal mode

We have $n'=O(z)$, $n''=O(z)$, and $n''\cdot n=O(z^2)$. The plane part of $v'$ is $O(z)$. Thus $n''\cdot v,n'\cdot v'=O(z^2)$, and
$$
                       \xi''+N\xi=O(z^2).
$$
As $Z=\xi^2+O(z^2)$, either $Z=o(z)$ or $\xi$ has order $e\in[0,1/2]$. In the latter case
$$
 e^2=j^2+k^2,\qquad j=-1+i b_*,\quad k=-1-i b_*,
 \qquad b_*^2=1-e^2/2,
 \tag{9}
$$
up to interchanging the pairs.

We need the angular momentum in this exceptional case. The leading frame matrix has eigenvalues $0,\pm i b_*\sigma$. A conserved vector of nonzero order in this frame would have leading coefficient killed by $S+q\sigma\mathrm{Id}$ for a nonzero rational order $q$. This is impossible. Thus the angular momentum is either zero or bounded with limiting direction normal to the plane. In the plane projections of $x',y'$ the respective coefficients of $x,y$ tend to $\sigma j,\sigma k$. From $x\cdot x',y\cdot y'\to0$, the other coefficients times $T$ tend to $-\sigma j P_0,-\sigma k Q_0$. Since $(n\cdot(x\times y)/T)^2\to-1$ and $v\times v'\to0$, the conserved real square $J^2$ satisfies
$$
 J^2=-\sigma^2(j P_0-k Q_0)^2,\qquad 0\le J^2\le IU .        \tag{10}
$$
The upper bound is the real Cauchy–Schwarz inequality.

If $e>0$, then $Z_0=0$, $C=P_0$, $E=Q_0$. With $q=C/E$ equations (6) and (10) give
$$
 0<\frac{IU-J^2}{IU}
   =\frac{4}{j^2 q+k^2/q+j^2+k^2}\le1.
$$
The strict inequality follows since $C E\ne0$. Write $j^2=L e^{i\theta}$, $k^2=L e^{-i\theta}$, with $L=1+b_*^2$. The denominator is real and at least 4. If $|q|\ne1$, its imaginary part forces $j^2q$ real, and the lower bound forces it positive. If $|q|=1$ the denominator is at most $2L+2(1-b_*^2)=4$, with equality only when $j^2q$ is positive. Thus $|j^2q+k^2|=L|1+q|$, whence $|\lambda|=|\mu|=U/I$ by (6), impossible.

If $e=0$, then $b_*=1$, $\lambda=2i\sigma^2=-\mu$. Write
$$
 c=C/I,\quad f=E/I,\quad y_0=c-f=U/(I\lambda),\quad
 r=|y_0|,\qquad T_0=c+f.
$$
By (7), $r\le |c|+|f|<r^{2/3}$, so $0<r<1$. Equation (10) yields
$$
 \frac{J^2}{IU}=\frac{(2-T_0+i y_0)^2}{2i y_0}\in[0,1].
$$
Choose $y_0=-ir e^{2i\phi}$. Then for some real $|\rho|\le1$,
$$
             T_0=2+r e^{2i\phi}-\rho\sqrt{2r}\,e^{i\phi}.
$$
But $|c|+|f|<1$ would put $T_0$ inside the ellipse with foci $\pm y_0$ and semimajor axis one. Put $x_0=\cos\phi$, $Y=4x_0-\rho\sqrt{2r}$. After rotation by $e^{-2i\phi}$ the real and imaginary components of $T_0$ are $x_0Y-(2-r)$ and $-Y\sin\phi$. The ellipse requires
$$
 (x_0Y-(2-r))^2+(1-r^2)((1-x_0^2)Y^2-1)<0 .
$$
Minimizing over real $Y$ gives the lower bound
$$
 \frac{(1-r^2)\big((2+2(1-r)^2)(1-x_0^2)-1\big)}{1-r^2+r^2 x_0^2}.
$$
Thus $|x_0|>1/\sqrt2$. On the other hand
$$
 |T_0|^2=(2-r)^2+8r x_0^2-2\rho\sqrt{2r}(2+r)x_0+2r\rho^2
 \ge \tfrac34(2-r)^2
$$
by completing the square. For $r\le1/2$ this exceeds 1. For $r>1/2$, on $|x_0|\ge1/\sqrt2$ the minimum first in $\rho$ occurs at $\rho=\operatorname{sgn}(x_0)$, and then at $|x_0|=1/\sqrt2$, since $(2+r)/(4\sqrt{2r})<1/\sqrt2$. The resulting lower bound is
$$
 4+r^2+2r-2\sqrt r(2+r)
 =1+(1-\sqrt r)(3-\sqrt r+r-r^{3/2})>1 .
$$
This is incompatible with the ellipse. The exceptional normal mode has been excluded.

### First distant correction

It remains to take $Z=o(z)$. We have in fact $p,q=O(z^2)$, by pairing (2) with $x,y$. Indeed $v''$ has plane component $O(z)$, so those products are bounded. The two star pairs therefore preserve their respective cubed ratios up to $O(z^2)$. More precisely, through order one the variations in $r_{13}^2,r_{24}^2$ relative to their constant terms are both the relative variation in $P+Z$, by (3) and $C\ne0$. The same holds for $Q+Z$.

There is no first variation in $P,Q$ of order less than one. Otherwise inertia and the potential at that order would give respectively $P_j+Q_j=0$ and $\lambda P_j+\mu Q_j=0$, contrary to $\lambda\ne\mu$. Consequently $L_1=-3\lambda P_1/(2P_0)$, and likewise for $M$. Denote the leading weighted distant reciprocal sum by $S_*$, nonzero since the leading squared lengths are opposite. Each distant edge has vector $d=\alpha x+\beta y+\chi v$, giving $\alpha x\cdot d\sim d^2/2$ and $\alpha x'\cdot d\sim\sigma j d^2/2$. Thus $x\cdot F_x$ and $x'\cdot F_x$ have coefficients $-S_*/2,-\sigma j S_*/2$ at order one, respectively. Equation (5) and its counterpart give
$$
 \sigma^2(1-j^2)P_1=-(1+2j)S_*,\qquad
 \sigma^2(1-k^2)Q_1=-(1+2k)S_*,\qquad P_1+Q_1=0 .
$$
If either prefactor vanishes the corresponding right side does not. Otherwise adding the two solved equations is impossible, since $k=-2-j$ and
$$
 \frac{1+2j}{1-j^2}+\frac{1+2k}{1-k^2}=\frac6{(1-j)(3+j)}\ne0.
$$
This excludes the case of four units.

## Two units and two weaker poles

Suppose now, exchanging the two variables if necessary, that $\lambda\ne0$, $\mu=0$. Then $h=1$, since $\gamma>0$ was seen to require both coefficients nonzero. The lengths $13,24$ are units and $14,23$ have pole orders strictly between zero and one. Since the two eigenvalues of $D$ on the null plane differ, $\sigma\ne0$, and the two eigenvalues of $S$ there are $\pm\sigma$. The limiting binary frequency squares coincide,
$$
 \Omega_1^2=(1+a)/r_{13}^3,\qquad
 \Omega_2^2=b(1+a)/r_{24}^3,\qquad
 (\Omega_1^2)_0=(\Omega_2^2)_0=\lambda=-4\sigma^2 .
$$
This last calculation uses ordinary binary coordinates. We give the details since leading cancellations between the two weaker poles are possible before the radial equations are imposed.

Set $u=q_3-q_1$, $v=q_4-q_2$ and take $w$ from the mass center of $13$ to that of $24$. In the rest of this section put
$$
 c=\frac{a}{1+a},\quad d=\frac1{1+a},\qquad
 \mu_1=c,\quad\mu_2=bc,\quad\nu=\frac{b(1+a)}{1+b},
$$
$$
 P=u^2,\quad Q=v^2,\quad W=w^2,\quad R=u\cdot v,\quad
 Y=(u+v)\cdot w,\qquad I=\mu_1P+\mu_2Q+\nu W .
$$
Here $P,Q,W$ are bounded, and the leading vectors satisfy $u_*=-v_*\ne0$, $U_*:=u_*\cdot w_*\ne0$, $(zu')_0=-2\sigma u_*$, $(zv')_0=-2\sigma v_*$, $(zw')_0=0$. The weaker edge vectors are $w+c(u+v)$ and $w-d(u+v)$ up to signs. Write
$$
 f=r_{14}^{-3},\quad g=r_{23}^{-3},\quad
 A=cb(f-a g),\quad B=c^2 b(f+g),\quad E=b(f+a^2 g).
$$
Then the exact equations give
$$
 \begin{split}
 u''&=-\Omega_1^2 u+F_1,\qquad v''=-\Omega_2^2 v+F_2,\\
 \mu_i F_i&=-A w-B(u+v)+O(z^2)\qquad(i=1,2),\\
 \nu w''&=-Ew-A(u+v)+O(z^2),\qquad
 P'''+\Omega_1^2 P'=2(u\cdot F_1)'+4u'\cdot F_1 .
 \end{split} \tag{11}
$$
There is the analogous radial equation for $Q$. The error terms come only from the two maximal edges and retain their order on differentiation.

Let $p\in(0,1)$ be the smaller weak pole order, so $A,B,E=O(z^{3p})$. We first show $p>2/3$. Suppose otherwise. If $A$ had a nonzero coefficient at $3p$, the right side of the radial equation for $P$, multiplied by $\mu_1$, would have nonzero coefficient $-2\sigma(3p-6)A_{3p}U_*$ at $3p-2\le0$. The terms with $B$ are of higher order since $u_*+v_*=0$. The left side has strictly positive order. Thus the two poles have equal order $p$ and $f,g$ satisfy $f_{3p}=a g_{3p}$. In particular $R,Y=O(z^{-2p})$ by the two weaker squared lengths.

In fact $A=o(z^2)$. Otherwise put $l=\operatorname{ord} A\le2$. The derivative of $K=u'\cdot v-u\cdot v'$ is
$$
 K'=(\Omega_2^2-\Omega_1^2)R+F_1\cdot v-u\cdot F_2.
$$
Thus $K=O(z^{\min(-2p,l-2)})$ because differentiation preserves any nonzero scalar order here. The same bound holds for $u'\cdot v$. The $B$ terms in the radial equation therefore have strictly higher order than $l-2$, since $3p-2p=p>0$. At order $l-2$ the term $-2\sigma(l-6)A_l U_*$ cannot cancel. This proves the estimate.

Whenever $A=o(z^2)$ and either both pole orders equal $p$, or $p>2/3$, the product $R$ is bounded. To check this, if $R$ diverged, the displayed identity would give $K=o(R)$, since the coefficients of $R$ all tend to zero. Hence $u'\cdot v,u\cdot v'=O(R)$. Differentiating $R$ three times using (11) now gives
$$
 R'''+4\lambda R'=o(R).
$$
For example, terms involving $A$ and its derivative contribute $o(1)$, and terms with $B$ and its derivative are $o(R)$. The leading coefficient at any order $j\in(-2,0)$ is multiplied by $\sigma^3 j(j^2-16)\ne0$, impossible. Therefore the two weaker squares, being bounded terms plus $2cY,-2dY$, have equal pole order and negative real leading ratio. This contradicts $f_{3p}=a g_{3p}$ in the supposed case $p\le2/3$. We have proved $p>2/3$, bounded $R$, and equal weak pole orders with $A_{3p}\ne0$.

Let $k=3p-2\in(0,1)$ and write $A_*=A_{3p}$, $Y_*=Y_{-2p}$. The radial equations now give first corrections of $P,Q$ at order $k$, with
$$
 \mu_1\sigma^2 k(k^2-4)P_k=-2A_* U_*(k-4),\quad
 \mu_1P_k+\mu_2Q_k=0,\qquad
 \Delta=P_k/P_0-Q_k/Q_0\ne0 .
 \tag{12}
$$
Indeed the indicial factor has no positive zero below 1 and the two forcings are opposite at the first order. The nonzero difference follows since the leading squared lengths have ratio with positive real cube, whereas $Q_k/P_k$ is negative real.

Here $w'=O(z)$. In fact $w''=O(z^{3p-1})$ with $3p-1>1$, so a first order of $w'$ strictly between $-1$ and 1 would have to be zero on the nonisotropic axis of $S$. But $W''=2(w')^2+2w\cdot w''$ has zero constant coefficient, and $w\cdot w''=O(z^p)$. Applying (11) to $Y$ gives
$$
 Y''+\lambda Y=\tfrac32\lambda U_*\Delta z^{-2+k}+o(z^{-2+k}).
$$
The terms with $w'$ are bounded, and those from the weak forces have positive order. The order $-2p\in(-2,0)$ is not an indicial root, so
$$
                5p=4,\qquad Y_* =\frac{3U_*\Delta}{2(1-p^2)}.
 \tag{13}
$$
In particular $p=2k$.

Let $S_*$ be the coefficient at $p$ of the two weak potential terms. The leading squares give $S_*=2A_*Y_*\ne0$. Equation (11) gives
$$
 \nu W''=-S_* z^p+o(z^p),\quad
 (\mu_1P+\mu_2Q)_p=S_*/(\sigma^2p^2).
$$
The coefficient at $p$ of
$$
 V=\frac{m_1m_3}{r_{13}}+\frac{m_2m_4}{r_{24}}
                         +\tfrac12\lambda(\mu_1P+\mu_2Q)
$$
is therefore $V_p/S_*=-1-2/p^2=-33/8$. But the function $V(P,Q)$ is stationary at the limiting pair. Since $p=2k$, expansion to second order and (12)–(13) instead give
$$
 \frac{V_p}{S_*}
 =\frac{3\lambda\mu_1 P_k\Delta}{8S_*}
 =\frac{(1-p^2)(k-4)}{k(k^2-4)}
 =\frac{27}{32}.
$$
This contradiction, using the same potential comparison as the [path calculation](path-exclusion.md), excludes the last possibility. Both ranks of the matching of maximal edges are now excluded.
