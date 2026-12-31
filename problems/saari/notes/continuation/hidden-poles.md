# Hidden complex poles in the spatial four-body problem

**Local claim.** Consider the analytic continuation of a real constant-inertia four-body trajectory in three dimensions. If at a finite complex time all positions and all six mutual distances are meromorphic, the positions have no poles there. A pole could a priori be invisible in the squared distances because a nonzero complex vector can have zero bilinear square.

Consequently the conclusion of [the entire trajectory argument](entire.md) holds for **globally meromorphic positions**. Indeed, if the positions are single-valued meromorphic on the whole plane, so are all squared distances. No loop avoiding their zeros and poles can flip any sign of the continued lengths. At a real base point every summand of the constant potential is strictly positive, so a nonempty flipped subset is impossible. This gives meromorphic distances even at the poles. The local result makes all positions entire, and the separate argument then applies. Neither argument establishes single-valued meromorphic continuation.

Rescale time so that $G=1$. Work in barycentric coordinates and use the complex **bilinear** dot product. Write $w_{ij}=m_i m_j$, $Y_{ij}=q_i-q_j$, $r_{ij}^2=Y_{ij}^2$. Put
$$
 I=\sum_i m_i q_i^2,\qquad H=\sum_{i<j}w_{ij}/r_{ij}=\sum_i m_i (q_i')^2,
 \qquad \mathcal L=\sum_i m_i q_i\times q_i'.
$$
These quantities continue as constants from the real motion. In particular $I,H>0$. If $\mathcal L^2=IH$, the original real motion is a relative equilibrium. Indeed for $\omega=\mathcal L/I$,
$$
 IH-\mathcal L^2= I\sum_i m_i|q_i'-\omega\times q_i|^2+I\sum_i m_i(\omega\cdot q_i)^2
$$
on the real interval. The right hand side would vanish there, and the resulting uniform rotation has no complex poles.

Write $t$ for local complex time with the event at zero. All big-O estimates refer to order of Laurent series at zero. Assume there is a pole. The position Gram matrix $Q=(q_i\cdot q_j)$ and the distances may have poles, but the mass trace is the positive constant $I$, and $\sum_{i<j} w_{ij}r_{ij}^2=(\sum m_i)I\ne0$.

## The graph of the largest vanishing order

Use the three-dimensional space of centered scalar labels, with bilinear mass form $\langle u,v\rangle_m=\sum m_i u_i v_i$. Projection of the positions onto any fixed spatial coordinate gives a row solution, written as a column of four labels, of
$$
 u''=-B(t)u,\qquad
 \langle u,Bv\rangle_m=\sum_{i<j}\frac{w_{ij}}{r_{ij}^3}(u_i-u_j)(v_i-v_j).
$$
There is a vanishing distance, since otherwise the linear equation has holomorphic coefficients. Let $L\ge1$ be the largest vanishing order, $p=3L$, and let $G_*$ contain exactly the edges of order $L$. Cancellation of the highest pole in $H$ requires at least two edges. The leading operator $B_0=(t^pB)(0)$ is singular, since the leading label of every nonzero meromorphic row solution lies in its kernel. This follows by comparing the two sides, since differentiation twice lowers order by at most two. The operator is nonzero because the off-diagonal entries of its mass-weighted Laplacian on four labels record the individual edge coefficients.

We use two facts about row solutions.

1. If all nonzero rows in the complex linear span of the three position rows have leading labels on a single line $v$, one can choose a basis $u_i$ of that span with strictly increasing orders $k_i$. Project onto a fixed linear functional taking value 1 on $v$ and eliminate leading coefficients. Let $y_i=c_i t^{k_i}(1+O(t))$ denote these scalar projections. Write $Q=\sum C_{ij} u_i u_j^T$ for a constant symmetric matrix of coefficients. If the smallest exponent $k_i+k_j$ with $C_{ij}\ne0$ is negative, any cancellation of this leading term requires a tie. There are at most three rows, so the only possible tie is
$$
 k_1+k_3=2k_2<0,\qquad 2 C_{13} c_1 c_3+C_{22}c_2^2=0,\qquad C_{13} C_{22}\ne0.
$$
In particular the leading coefficient remains nonzero if one factor in these products is multiplied by $P(k_j)=k_j(k_j-1)$, since $P(k_1)+P(k_3)-2P(k_2)=2(k_2-k_1)^2\ne0$.
2. The same hypothesis with $\langle v,v\rangle_m\ne0$ is impossible at a pole. The Wronskian $\langle u_i,u_j'\rangle_m-\langle u_i',u_j\rangle_m$ is constant, with nonzero leading coefficient of order $k_i+k_j-1$ for distinct basis rows. Every pair would have $k_i+k_j=1$. Hence there are at most two rows, one of negative order. The constant mass trace of $Q$ forces the coefficient of the square of the negative-order row to vanish, since its leading mass square is nonzero. All remaining terms tend to zero, contrary to $I>0$.

We next exclude rank two of $B_0$. If the graph is disconnected, the kernel line consists of real componentwise constant labels up to a complex factor, contradicting fact 2. For a connected graph the kernel line $v$ must be null. Write $m$ for the minimum exponent in fact 1. It is nonpositive by the constant mass trace. The leading coefficient must cancel since $G_*$ is connected, some edge there has $v_i\ne v_j$, and its square tends to zero. Thus the tie in fact 1 holds, possibly with $2k_2=0$.

Fix the functional defining $y_i$ above. On its kernel, choose two output coordinates making the restriction of $B_0$ invertible onto those coordinates. Solve those two components of $t^p B u_i=-t^p u_i''$. This gives
$$
 u_i=y_i a(t)+t^p E(t)u_i'',\qquad
 u_i/y_i=a(t)+t^{p-2}P(k_i)b+O(t^{p-1}),
$$
where $a,E$ are holomorphic, $a(0)=v$, and $b=E(0)v$ satisfies $B_0b=-v$. Indeed $v$ is in the image of $B_0$, the mass-orthogonal complement of its null kernel line. The two selected coordinates determine a vector in that image uniquely.

In the expansion of $Q$, the term proportional to $a(t)a(t)^T$ has a meromorphic scalar coefficient. The first correction is a nonzero multiple of $v b^T+b v^T$ at order $m+p-2$, by the noncancellation in fact 1. All further corrections have higher order. If the scalar coefficient had lower order and that order were nonpositive, some edge of $G_*$ would not vanish. If both terms had positive order, the mass trace would tend to zero. Hence $m+p-2\le0$, and its Gram coefficient is
$$
 v d^T+d v^T,\qquad B_0d\text{ a nonzero multiple of }v .
$$
For every edge of $G_*$, the Gram coefficient forces $(v_i-v_j)(d_i-d_j)=0$. Therefore only edges within a level set of $v$ can contribute to $B_0 d$. Its mass sum on each such set vanishes by cancellation of the ends of each edge. Since all masses are positive and $v$ is constant on each nonzero level set, this contradicts the asserted nonzero proportionality.

A rank-one centered Laplacian has a complete graph on its nonisolated vertices, since its full symmetric mass-weighted matrix factors as a constant times a column times its transpose. It therefore gives a triangle. We have reduced the graph to a triangle. The leading operator from the three triangle edges has rank one on the internal label plane, since its kernel contains a nonconstant triangle label and its off-diagonal weights are nonzero.

## Triangle coordinates and a possible exterior zero

Relabel the triangle 123. Let $a=(a_i)$ be a nonzero centered triangle label in the kernel of its leading internal operator. Its three entries are distinct, by the weighted equations at the vertices. Choose any complementary centered triangle label $b=(b_i)$. For $i\le3$ write
$$
 q_i=Q_T+a_i Y+b_i Z,\quad
 D=Q_T-q_4,\quad
 R_i=r_{i4},\quad
 \mu=\frac{m_4\sum_{i\le3}m_i}{\sum_i m_i}.
$$
Let $A,C,E$ be the three entries of the symmetric triangle mass matrix in this basis, namely $\sum m_i a_i^2,\sum m_i a_i b_i,\sum m_i b_i^2$, respectively. All three internal products $Y^2,Y\cdot Z,Z^2$ are $O(t^{2L})$ because the three internal squared distances determine them linearly. Also $D^2=I/\mu+O(t^{2L})$.

The internal force form in the coordinates $(Y,Z)$ is
$$
 \sum_{i<j\le3}\frac{w_{ij}}{r_{ij}^3}
 \begin{pmatrix}a_i-a_j\\ b_i-b_j\end{pmatrix}
 \begin{pmatrix}a_i-a_j& b_i-b_j\end{pmatrix}
 =
 \begin{pmatrix}\lambda+\theta^2\Lambda&\theta\Lambda\\
 \theta\Lambda&\Lambda\end{pmatrix},
 \qquad \Lambda\sim \Lambda_0 t^{-p},\quad \theta=O(t).
$$
Here $\Lambda_0\ne0$ because of the leading rank-one form with kernel $a$. Set $W=Z+\theta Y$, $H_T=\sum_{i<j\le3} w_{ij}/r_{ij}$. For a scalar triple $c$, put
$$
 K_c=\sum_{i\le3} w_{i4} c_i/R_i^3,\qquad
 F_c=\sum_{i\le3} w_{i4} c_i(D+a_i Y+b_i Z)/R_i^3.
$$
Newton's equations and the potential identity are
$$
 \begin{aligned}
 A Y''+C Z''&=-\lambda Y-\theta\Lambda W-F_a,\\
 C Y''+E Z''&=-\Lambda W-F_b,\\
 \mu D''&=-F_{\boldsymbol 1},\\
 H_T&=\lambda Y^2+\Lambda W^2.
 \end{aligned} \tag{1}
$$

We will use a spatial null frame when $Y$ has a pole of maximal order $s$. Its leading coefficient is null since $Y^2$ vanishes. Choose conjugate null axes and a real unit third axis so that a square is $2xy+h^2$, $Y_x\sim c_x t^{-s}$ and the other two components have higher order. If all Gram products are bounded, any two vector combinations $U,V$ with zero $x$ coefficient at order $-s$ have limiting Gram matrix of rank at most one. Indeed, subtract $(U_x/Y_x)Y,(V_x/Y_x)Y$, respectively. Their limiting products have not changed since the multipliers tend to zero. Their $x$ coordinates are now zero and only their $h$ coordinates contribute to their products.

Suppose an exterior distance vanishes. At most two do, because $I>0$. Every scalar row has leading $Z$ label zero by the leading kernel condition. If the maximum exterior vanishing order is $l$, the $D$ equation forces a leading linear relation
$$
 \sum_{i:\ \operatorname{ord}R_i=l}
 k_i(D_*+a_iY_*)=0
$$
with nonzero weights $k_i$, where the stars denote the leading coefficients of that row. If the weights sum to zero, their weighted sum with the distinct $a_i$ is nonzero, and all leading labels are pure $D$, excluded by fact 2. Otherwise all rows lead on a line $(Y_*,Z_*,D_*)=(1,0,d)$ up to scale. If two exterior lengths vanished, the third would be finite by constant inertia, so all Gram products would be bounded. Applying the bounded-Gram observation to $Z,D-dY$ would give $(D\cdot Z)(0)=0$. Then $R_i(0)^2=I/\mu+2a_i (Y\cdot D)(0)$, impossible for two distinct zero indices.

Thus only one exterior distance, say $R_j$, vanishes, and $d=-a_j\ne0$. Indeed if $a_j=0$, the other two entries of the centered nonzero label $a$ would be in a real ratio and $A\ne0$, contradicting fact 2 for the line $(1,0,0)$. Let $U=D+a_jY+b_jZ$. From the squares of $D,U,U-D$ we have $D\cdot U\to I/(2\mu)\ne0$. Write $q=3l<p$ in this paragraph. For a scalar row of order $k$ we have
$$
 U=O(t^{k+q-2}),\qquad
 U/Y=c P(k)t^{q-2}+O(t^{q-1})
$$
with a common nonzero $c$, by solving the $D$ equation in (1) for the sole singular term. All exterior forces on that row are therefore $O(t^{k-2})$. Equation (1) gives $W=O(t^{k+p-2})$ and $\lambda=O(t^{-2})$. Since $D\cdot U$ has nonzero finite limit, the minimum exponent in fact 1 is negative. Since $D^2$ is bounded and $d\ne0$, the tie there is necessary. Thus $2k_2+q-2=0$ by applying the noncancellation with $P(k)$ to $D\cdot U$. It follows that
$$
 H_T=O(t^{2L-2})+O(t^{2k_2+p-4})
     =O(t^{2L-2})+O(t^{p-q-2}).
$$
Since $p-q\ge3$, this is bounded, contradicting the single exterior pole in $H$.

Thus **none of the exterior lengths vanish**. A scalar row of negative order now has leading label $(1,0,0)$ up to scale, since the $D$ equation has regular coefficients and the leading internal operator has kernel $a$. In particular $Y$ has a pole of maximal order $s$. Choose the null frame above. The $D$ equation also shows that every scalar row of order $k\ge2$ has leading $D$ coefficient zero. Equation (1) gives
$$
 W=O(t^{k+p-2})\quad\text{on any scalar row of order } k,
 \qquad \lambda=O(t^{-2}),
 \tag{2}
$$
the second estimate by using the row of largest pole order.

## Exterior distances that might have poles

Let $\eta=Y\cdot D$. Put $u=D_x/Y_x=O(t)$, $v=Z_x/Y_x=O(t)$. We have
$$
 (D_h-uY_h)^2=D^2-2u\eta+u^2 Y^2,\qquad
 (Z_h-vY_h)^2=O(t^{2L}).
$$
Consequently
$$
 D\cdot Z=v\eta+u Y\cdot(Z-vY)+(D_h-uY_h)(Z_h-vY_h).
$$
If $\eta$ is regular then $D\cdot Z\to0$ and all exterior lengths are regular. If $\eta$ has a pole, then $D\cdot Z=o(\eta)$, and every $R_i$ with $a_i\ne0$ has the same pole order $j>0$, with $\eta$ of pole order $2j$.

We also record an estimate for $\theta$. Suppose
$$
 H_T=O(t^{2L-2}).
$$
Choose a local cube root $\sigma=\Lambda^{-1/3}$ of order $L$ and set $\epsilon=\lambda/\Lambda$. The normalized matrix
$$
 M=\begin{pmatrix}\theta^2+\epsilon&\theta\\\theta&1\end{pmatrix}
$$
has linear coordinates $w_e/(r_e/\sigma)^3$ because the three internal edge directions are distinct. Thus $u_e=r_e/\sigma$ are locally nonzero holomorphic functions of $\theta,\epsilon$ after the choices of branches at the event. Define $\Phi=\sum_e w_e/u_e=\sigma H_T$. Differentiating in the three linear coordinates of $M$ yields
$$
 d\Phi=\tfrac13\operatorname{tr}(P_*\,dM),
$$
where $P_*$ is the matrix with quadratic values $u_e^2$ on the three internal edge directions. Along the trajectory it is the Gram matrix of $Y,Z$ divided by $\sigma^2$. By hypothesis and (2), both $\Phi$ and $\epsilon$ are $O(t^{p-2})$. Thus $\theta=O(t^{p-2})$ if $Y\cdot Z$ has exact order $2L$, by $\partial_\theta \Phi(0,0)\ne0$.

Even if $\partial_\theta\Phi(0,0)=0$, we have $\theta^2=O(t^{p-2})$. To see this, the lower diagonal entry of $P_*(0,0)$ is zero since $\operatorname{tr}(P_*M)=\Phi$. Hence its only nonzero entry in this case is the upper diagonal, say $c\ne0$. Write $d_e=a_i-a_j$, $s_e=(b_i-b_j)/d_e$, $h_e=w_e d_e^2/u_e^3$. The moments of $h_e$ against $1,s_e,s_e^2$ are $\theta^2+\epsilon,\theta,1$. At the origin $\partial_\theta h_e=h_e(s_e-\sum_f h_f s_f^3)$, by matching those three moments. Thus $\sum (\partial_\theta h_e)^2/h_e=1$. Since each summand $w_e/u_e$ is proportional to $h_e^{1/3}$ and has derivative $c/3$ with respect to $h_e$ at the origin, $\partial^2_\theta\Phi(0,0)=(c/3)(2-2/3)\ne0$. This proves the estimate.

## Nonisotropic internal label

Suppose $A\ne0$, and choose $b$ mass-orthogonal to $a$, so $C=0$. There is only one independent polar part with negative leading order. Otherwise two negative-order rows could be chosen with distinct orders and leading label $a$, contradicting constancy of their Wronskian. Thus in our null frame the $h,y$ rows are regular. Constancy of the Wronskian of the $x,h$ rows forces $Y_h(0)=0$, by comparing the coefficient of $t^{-s-1}$. Consequently $Y_y=O(t^{s+2})$ by $Y^2=O(t^{2L})$. Then $Y\cdot Z=O(t^{2L})$ gives $Z_y=O(t^{s+1})$. Since $Z_x=O(t^{-s+1})$, $Z^2=O(t^{2L})$ forces $Z_h(0)=0$. Comparing the $t^{-s}$ term in the same Wronskian now gives $Y_h=O(t^2)$. Here $D_x''=O(t^{-s})$ ensures that $D_x$ is regular or has order at least $2-s$, so its terms do not contribute. We have
$$
 Y_y=O(t^{s+\min(2L,4)}),\qquad
 \lambda\sim-A s(s+1)t^{-2}
$$
by the square of $Y$ and the $Y_x$ equation in (1).

First suppose $\eta$ has a pole of order $2j$. Then $D_y$ has order $d=s-2j\ge0$. Indeed $Y_h D_h$ and $Y_y D_x$ are bounded. Since the leading $D$ component of a row of order at least two must vanish, $d=0$ or 1. The $Z$ equation gives $W_x=O(t^{p-s-1})$, $W_h=O(t^p)$.

If all three exterior lengths have pole order $j$, all exterior force coefficients are $O(t^{3j})$. In particular $F_{b,y}=O(t^{s+j})$. Using $Z_y=O(t^{s+1})$ in (1) gives $W_y=O(t^{p+s-1})$. Since $Z_y=-\theta Y_y+W_y$, two substitutions give $Z_y=O(t^{s+3})$, $W_y=O(t^{p+s+1})$. Hence $Y\cdot W=O(t^p)$, $W^2=O(t^{2p})$. The three internal lengths have exact order $L$, so $Y^2$ has exact order $2L$. If $L\ge2$, (1) gives $H_T\to0$, contradicting $H>0$ as the exterior terms also vanish. If $L=1$, then $Y_y\sim c t^{s+2}$ with $c\ne0$. In the $Y_y$ equation the coefficient at order $s$ gives $A((s+2)(s+1)-s(s+1))c=0$, impossible.

There is also the possibility that $a_i=0$ and $R_i$ has a smaller pole order $0<j'<j$. Set $r=2(j-j')\ge2$. From bounded $D^2$, regular $D_h$, and the exact order $d$ of $D_y$, we get $D_x=O(t^{-d})$. Since $Z_h(0)=0$ and $Z_y=O(t^{s+1})$, we have $D\cdot Z=D_yZ_x+O(t)$. Now $b_i\ne0$ and $R_i^2=I/\mu+2b_i D\cdot Z+O(t^{2L})$, so $Z_x$ has exact order $-d-2j'=-s+r$. The other two exterior terms of $F_{b,x}$ are $O(t^{j-d})$ and the exceptional one is $O(t^{j'-d})$. The second equation of (1) gives
$$
 W_x=O(t^{p-2-d-2j'}),\qquad
 \theta=(W_x-Z_x)/Y_x=O(t^r),\qquad
 W_y=O(t^{p+\min(s-1,d+3j')}).
$$
It follows that $W^2=O(t^{2p-1})$ since $\min(r-1,j')\ge1$. All three exterior potential terms vanish. Thus (1) and $H_T\to H\ne0$ force $L=1$ and $Y^2$ of exact order two. Again $Y_y\sim c t^{s+2}$ with $c\ne0$. In the $Y_y$ equation, $\theta\Lambda W_y=O(t^{s+1})$ since $r+\min(s-1,d+3j')\ge s+1$, and $F_{a,y}=O(t^{s+j})$ because $a_i=0$. The same impossible coefficient at order $s$ results.

If one exterior length $R_i$ is regular, necessarily $a_i=0$ and $b_i\ne0$. Then $F_{b,y}$ has exact order $d$, since only edge $i4$ contributes there and $Z_y=O(t^{s+1})$. The order of $Z_y''$ is at least $s-1>d$, so $W_y$ has exact order $p+d$. The leading term of $Y\cdot W$ is $Y_x W_y$ at order $p-2j$. Since $Y\cdot W=O(t^{2L})$, we have $L\ge 2j$. Also $W^2=O(t^{2p-2j-1})$, and (1) gives $H_T=O(t^{2L-2})$. The estimate just proved for $\theta$ now implies $\theta=o(t^{2j})$. If $L>2j$, use $\theta^2=O(t^{3L-2})$. If $L=2j$, then $Y\cdot Z$ has exact order $2L$, giving $\theta=O(t^{3L-2})$. We have $D\cdot W\to0$ by the component bounds, hence $D\cdot Z\to0$. This forces $R_i^2\to I/\mu$. In the limit the only potential term left would give $H\sqrt I=w_{i4}\sqrt\mu$ in absolute value. This contradicts the real convexity bound $H\sqrt I\ge(\sum w_e)^{3/2}/\sqrt{\sum m_i}$, since $\mu\sum m_i=\sum_{k\le3}w_{k4}<\sum w_e$. Thus $\eta$ is regular.

Now all Gram products are bounded, so in particular $D_y=O(t^s)$. The $y$ row is not identically zero, since that would also make its conjugate $x$ row zero on the original real interval. If it has order at least two, its leading label must be $a$, hence its order $k$ is at least $s+2$. The Wronskian with the $x$ row would have nonzero leading coefficient at positive order $k-s-1$. This is impossible, so $s=1$ and the $y$ row has order one, with $D_y\sim d_y t$, $d_y\ne0$.

Now $D,Z$ are regular and $D_h(0)\ne0$. The order $-1$ term of the Wronskian of the $x,h$ rows forces $Y_h=O(t^2)$. Thus
$$
 Y_y=O(t^{1+\min(2L,4)}),\qquad
 \eta_0=(Y\cdot D)(0)\ne0,\qquad K_a(0)=0.
$$
The last assertion follows from regularity of $D''$ in (1). The $Z$ equation gives $W_x=O(t^{p-1}), W_h=O(t^p), W_y=O(t^{p+1})$. For the last bound, first regularity of $Z_y''$ gives $W_y=O(t^p)$, hence $Z_y=O(t^3)$, and substitution improves the bound. Therefore $Y\cdot W=O(t^p)$, $W^2=O(t^{2p})$. The internal squared lengths have common exact order $2L$, so $Y^2\sim c t^{2L}$ with $c\ne0$, since $Z=-\theta Y+W$. The $Y_x$ equation gives $\lambda\sim-2A/t^2$, and
$$
 H_T\sim-2A c t^{2L-2}. \tag{3}
$$
If $L=1$, then $Y_y\sim c' t^3$ with $c'\ne0$. The order-one coefficient in the $Y_y$ equation is $(6-2)A c'=0$, since $K_a(0)=0$ and $\theta\Lambda W_y=O(t^2)$. Thus $L\ge2$.

For the next calculation, orient the three triangle edges cyclically, set $d_e=a_i-a_j$, and let $s_e=(b_i-b_j)/d_e$. The leading squared lengths are proportional to $d_e^2$, and the leading kernel condition says $w_e d_e/(\lim t^{-L}r_e)^3$ is common to all three edges. Thus the $d_e/\sqrt{w_e}$ are proportional to fourth roots of unity. Since the three nonzero $d_e$ sum to zero, all must lie on one real line through zero. The two perpendicular axes cannot both balance with only three terms. Therefore the $d_e$ are proportional to signed $\sqrt{w_e}$, and the leading ratios of length to $d_e$ all agree by the common kernel coefficient. Rescale $a,Y$ to have $d_e^2=w_e$. Then the $d_e$ are real, the ratios of $r_e/d_e$ tend to one, and we may take $b$ real. We have $\sum d_e=\sum d_e s_e=0$, $S=\sum d_e s_e^2\ne0$ by the distinct slopes.

Choose $\rho^2=Y^2$ with $r_e/(d_e\rho)\to1$. Write
$$
 \alpha=-\theta,\qquad \beta=Y\cdot Z/\rho^2=\alpha+O(t^L),\qquad
 \gamma=Z^2/\rho^2=2\alpha\beta-\alpha^2+O(t^{4L}).
$$
The internal part of the $Z$ force is
$$
 \rho^{-3}\sum_e d_e s_e (Y+s_e Z)
            (1+2s_e\beta+s_e^2\gamma)^{-3/2}.
$$
Its $x$ component is $O(t^{-1})$ by (1). Multiplying by $\rho^3/Y_x$ and expanding gives
$$
 S(\alpha-3\beta)+O(\alpha^2)+O(t^{2L})=O(t^p).
$$
Thus $\alpha=O(t^L)$, $\alpha=3\beta+O(t^{2L})$. Expansion of the internal potential now gives
$$
 H_T=\rho^{-1}\sum_e d_e (1+2s_e\beta+s_e^2\gamma)^{-1/2}
     =3S\beta^2/\rho+O(t^{2L}).
$$
By (3), $\beta^2$ has exact order $3L-2$.

Dotting the $Z$ equation with $Y$ yields
$$
 K_b(0)\eta_0=2 S\lim_{t\to0}\beta/\rho.
 \tag{4}
$$
Indeed $Y\cdot Z''\to0$ by the component bounds above, and the internal force dotted with $Y$ equals $-2S\beta/\rho+O(t^L)$. If $L>2$, both $K_a(0),K_b(0)$ vanish. Thus the three $R_i(0)^{-3}$ agree, although the three distinct numbers $R_i(0)^2=I/\mu+2a_i\eta_0$ lie on a real affine line and cannot all have equal moduli.

It remains to take $L=2$. The $Y_y$ equation gives $K_a=O(t^2)$ because $D_y$ has order one, $Y_y=O(t^5)$, $Z_y=O(t^7)$ and $\theta\Lambda W_y=O(t^3)$. Write $\eta=Y\cdot D$. Then
$$
 R_i^2=I/\mu+2a_i\eta+2 b_i\alpha\eta_0+O(t^3).
$$
The function $f(u)=\sum_{i\le3} w_{i4}(I/\mu+2a_i u)^{-1/2}$, with local branches chosen to match $R_i$, satisfies $f'(\eta(t))=-K_a+O(t^2)=O(t^2)$, and therefore $f(\eta(t))=f(\eta_0)+O(t^3)$. The exterior potential changes by $-K_b(0)\eta_0\alpha+O(t^3)$, which by (4) equals $-6S\beta^2/\rho+O(t^3)$. The internal potential changes by $+3S\beta^2/\rho+O(t^3)$. Their sum has a nonzero coefficient at order two, a contradiction.

## Isotropic internal label

Now $A=0$, so $C\ne0$. Boundedness of $H_T$ and (1)–(2) give $W^2=O(t^p)$. Thus $Z^2=o(t^{2L})$. We must have
$$
 Y\cdot W\sim c t^{2L},\qquad c\ne0.
 \tag{5}
$$
Otherwise the leading squared lengths would be proportional to the squares of the differences of $a_i$, and the leading kernel condition would again make those differences real up to a single common factor, using the cyclic sum to exclude a mixture of perpendicular fourth-root directions. This would contradict $A=0$ for a nonzero centered label.

The $h$ coordinate of $Y$ cannot be $O(t)$. If it were, the $h$ row would be regular, $Y_y=O(t^{s+2})$, and $Z_y=O(t^s)$ by the product $Z\cdot Y$. If $\eta$ is regular then $D_y=O(t^s)$ as well. If $\eta$ has a pole of order $2j$, then $D_y=O(t^{s-2j})$, but **all** exterior force coefficients are $O(t^{3j})$. Indeed $A=0$ excludes any zero entry of $a$. In either case $F_{b,y}=O(t^s)$. Therefore $Z_y=-\theta Y_y+O(t^{p+s-2})$ by (1), hence $Z_y=O(t^{s+1})$. Substituting again improves this to $Z_y=O(t^{s+2})$ and then $W_y=O(t^{p+s})$. Since $W_x=O(t^{p-s-2})$, $W_h=O(t^p)$, this would give $Y\cdot W=O(t^p)$, contrary to (5).

Write $Y_h\sim c_h t^{-n}$ where $0\le n<s$. The orders of the three coordinates of $Y$, in the order $x,h,y$, are
$$
 k_x=-s,\qquad k_h=-n,\qquad k_y=s-2n.
$$
Indeed $Y_y\sim c_y t^{s-2n}$ with $2 c_x c_y+c_h^2=0$. For each coordinate $i$, we have $Z_i=O(t^{k_i+1})$ and $F_{b,i}=O(t^{k_i})$. For a negative-order $h$ row this follows from the leading label condition, and for $n=0$ the $h$ row is regular. In detail, $D_x,Z_x=O(t^{-s+1})$; when $n=0$, boundedness of $Z\cdot Y$ first gives $Z_y=O(t^s)$, then $Z^2=O(t^{2L})$ forces $Z_h(0)=0$. Using $Z\cdot Y=O(t^{2L})$ gives the improved bound on $Z_y$ for every $n$. Also $D_i=O(t^{k_i})$ when $\eta$ is regular, by the product $Y\cdot D$. If $\eta$ has a pole of order $2j$, the same calculation gives $D_y=O(t^{s-2n})+O(t^{s-2j})$, which suffices for the force bound because of the factor $O(t^{3j})$.

The second equation in (1) now reads
$$
 W_j=-\frac{C}{\Lambda_0} P(k_j)c_j t^{p+k_j-2}+O(t^{p+k_j-1}).
 \tag{6}
$$
The coefficient in $Y\cdot W$ at order $p-2-2n$ is $C c_h^2(s-n)^2/\Lambda_0\ne0$. By (5),
$$
 L=2n+2,\qquad p=6n+6,\qquad
 W^2=O(t^{2p-4-2n}),\qquad H_T=O(t^{2L-2}).
 \tag{7}
$$

In particular $H_T\to0$. Thus $\eta$ has no pole, since otherwise all exterior potential terms would tend to zero as well, contrary to $H>0$. By (5) and $\theta=O(t)$, $Y\cdot Z$ has exact order $2L$. The earlier estimate for $\theta$ therefore gives
$$
 \theta=O(t^{p-2}),\qquad Z_j=O(t^{p-2+k_j}),\qquad
 D\cdot Z=O(t^{2L}),\qquad \lambda=O(1).
 \tag{8}
$$
Here the bound on $\lambda$ follows from the first equation of (1) in the $x$ component, since $A=0$.

Use the exterior product for angular momentum. With $A=0$, the internal contribution is
$$
 J_T=C(Y\wedge Z'+Z\wedge Y')+E Z\wedge Z'.
$$
Each component $ij$ is $O(t^{p-3+k_i+k_j})$ by (8). Conservation of $J_T+\mu D\wedge D'$ implies $J_T'=D\wedge F_{\boldsymbol 1}=K_a D\wedge Y+K_b D\wedge Z$. The $xh$ entry of $D\wedge Y$ has exact order $-s$. Indeed $(D_h-Y_hD_x/Y_x)^2$ tends to $I/\mu$, as seen by squaring $D-(D_x/Y_x)Y$. The $xh$ entry of $D\wedge Z$ is $O(t^{p-2-s-n})$. Hence
$$
 K_a=O(t^{p-4-n}).
 \tag{9}
$$

If $s<p-3-n$, all components of $J_T$ tend to zero. Further, $D^2=I/\mu+O(t^{2L})$ gives $D\cdot D'\to0$ and $D'^2+D\cdot D''\to0$. By (1), (7), (8) and (9),
$$
 -\mu D\cdot D''=D\cdot F_{\boldsymbol1}\longrightarrow H.
$$
To see the last equality, subtract the exterior potential $\sum w_{i4}/R_i$; the difference is $-K_a Y\cdot D-K_b Z\cdot D+O(t^{2L})$. Thus the bilinear square of the conserved angular momentum is $\mu^2\lim(D^2 D'^2-(D\cdot D')^2)=IH$, impossible for a pole.

Finally, suppose $s\ge p-3-n=5n+3$. In (6) the leading coefficient of $W^2$ is nonzero, since for $d=s-n\ge4n+3$,
$$
 P(-s)P(s-2n)-P(-n)^2=d^2\bigl(d^2-2n^2-2n-1\bigr)\ne0.
$$
By (8), $\lambda Y^2=O(t^{2L})$, so $H_T$ has exact order $2L-2$. On the other hand $R_i^2=I/\mu+2a_i\eta+O(t^{2L})$, where $\eta=D\cdot Y$ is holomorphic. As above use $f(u)=\sum w_{i4}(I/\mu+2a_i u)^{-1/2}$. Its derivative along $\eta$ satisfies $f'(\eta(t))=-K_a+O(t^{2L})=O(t^{2L-2})$ by (9). The variation of the exterior potential is therefore $O(t^{2L-1})$. This cannot cancel the leading term of $H_T$, completing the exclusion of hidden poles.
