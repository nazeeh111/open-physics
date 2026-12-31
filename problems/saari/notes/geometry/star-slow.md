# A shrinking inner triangle at a star pole cannot have a slow clock

Use [the maximal-star reduction](star-reduction.md), equations (1)–(5). Assume $14,24,34$ have maximal pole order, normalized to one in $z$. Suppose the inner lengths tend to zero. The exclusion for two faster zeros uses no mass hypothesis. Thus all three have the same order $e>0$. We prove that
$$
                         (z^{3e/2} z'/z)_0\ne0.
$$

## Slow differentiation

Suppose the displayed limit is zero. Put $x=z^e$, $d=1/e$, $D=x^{3/2}\partial_{\rm time}$, $k=Dx/x$ and $c=\nu_x k>0$. Orders in this note are in $x$. Scalar differentiation by $D$ raises the order of a nonconstant leading term by $c$. At scale $z^{3e/2}$ the leading skew frame rate is zero. Indeed its square kills both the outer limit and the leading inner line by the zero-clock argument of the reduction, and a skew matrix in dimension three whose square kills a nondegenerate plane is zero. Thus $D$ on moving-frame vectors, including the frame connection, raises order by at least some $\epsilon>0$. The unscaled positions have order at least $-d$ and $w^2$ is bounded.

Use any constant basis $u,v$ of inner columns with the first column carrying the leading inner line and the second column having zero leading term. Define
$$
 Y=(u,v),\quad Y''=-x^{-3}Y L+F,\quad
 G=x^{-2}Y^\mathsf T Y,\quad B=x^{-2}Y^\mathsf T DY,\quad
 N=x^{-2}(DY)^\mathsf T DY .
$$
Here $L$ is the varying scaled force matrix and $F=O(x^{2d})$. In an orthonormal label basis the force is symmetric. In other bases it transforms by similarity. All four matrices $L,G,B,N$ are bounded by the scaled estimates in the reduction. In fact $L_0$ is singular with rank one, so it is nonscalar. The initial terms give $B_0=0$, $N_0=G_0 L_0$ symmetric. The equations are
$$
 \begin{aligned}
  (D+2k)G&=B+B^\mathsf T,\\
  (D+k/2)B&=N-G L+O(x^{1+d}),\\
  (D-k)N&=-L^\mathsf T B-B^\mathsf T L+O(x^{1+d}).
 \end{aligned}                                                    \tag{1}
$$
Write $V=x U_{\rm inner}=U x+O(x^{1+d})$, where $U>0$ is the full potential. As a function of $G$, $V$ is analytic near $G_0$ because the rescaled lengths are units with fixed local signs. The force entries have the same property. For $G\mapsto aG$ near $a=1$, $V,L$ scale by $a^{-1/2},a^{-3/2}$.

## Nonzero trace

Use an orthonormal eigenbasis, so $L_0=\operatorname{diag}(0,\theta)$ with $\theta\ne0$. Symmetry of $G_0L_0$ and $V_0=0$ give $G_0=\operatorname{diag}(P,0)$, $P\ne0$. Let
$$
 \rho=\min\{\nu_x G_{12},\nu_x G_{22},\nu_x(v\cdot w/(u\cdot w))\}.
$$
It is positive and at most one since on the first diagonal axis $V$ vanishes identically while $V$ has order one. Thus $L_{11},L_{12}=O(x^\rho)$.

We first have $B_{12},B_{21}=o(x^\rho)$. If their minimum order were $l\le\rho$, they would be opposite to that order by (1), and $N_{12}=O(x^{\min(\rho,c+l)})$. The last equation of (1) at entry 12 would have sole term $-\theta B_{21}$ at order $l$, impossible.

Project $v$ onto the nondegenerate plane of $u,w$ with unit normal $n$:
$$
 v=A u+B_* w+\xi n,\quad
 A=O(x^\rho),\quad B_*=O(x^{2+2d+\rho}),\quad
 \xi=O(x^{1+\rho/2}).
$$
These bounds follow from $u\cdot w$ of order $-2d$ and inversion of the two-by-two Gram matrix. The normal component of $Du$ is $o(x)$ since $(Du)^2=o(x^2)$, $u\cdot Du=O(k x^2)$ and $w\cdot Du=o(x^{-2d})$. Consequently $n\cdot Dv=A n\cdot Du+B_* n\cdot Dw+D\xi=o(x^{1+\rho/2})$. The plane part of $Dv$ has square $o(x^{2+\rho})$, using $u\cdot Dv=o(x^{2+\rho})$ and $w\cdot Dv=O(x^{\rho-2d})$. Thus $N_{22}=o(x^\rho)$.

Entry 22 of the middle equation of (1) gives $G_{22}=o(x^\rho)$ since $B_{22}=(D+2k)G_{22}/2$. Comparing entries 12 and 21 gives $P L_{12}+\theta G_{12}=o(x^\rho)$. But
$$
                      P L_{12}=-3\theta G_{12}+o(x^\rho).
$$
Indeed the limiting square of an edge with label coordinates $(a,b)$ is $Pa^2\ne0$. Differentiating its inverse cube with respect to $G_{12}$ and multiplying by $ab$ gives $-3/P$ times its inverse cube multiplied by $b^2$. A change of $G_{11}$ alone preserves the zero off-diagonal entry. Hence $G_{12}=o(x^\rho)$. Finally $v=O(x^{\rho-d})$ by its projection, so $x^3 v''=(D^2-3kD/2)v=o(x^{\rho-d})$. The $v$ equation paired with $w$ now gives $v\cdot w/(u\cdot w)=o(x^\rho)$, contradicting the minimum.

## Nilpotent leading force

Use a null basis of the label plane with metric matrix $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$, the second basis vector spanning $\ker L_0$. Write
$$
  G=\begin{pmatrix}P&R\\R&Q\end{pmatrix},\quad
  L=\begin{pmatrix}a&b\\f&a\end{pmatrix},\quad
  a_0=b_0=0,\quad f_0\ne0.
$$
Symmetry of $G_0 L_0$ gives $Q_0=0$. Summing the three edge forms with the off-diagonal label metric gives
$$
             V=P b+2 R a+Q f,\qquad
              dV=-(b\,dP+2a\,dR+f\,dQ)/2.                     \tag{2}
$$

**The entry $R_0$ is nonzero.** Otherwise $P_0\ne0$. Write the inner positions as $p_i u+q_i v$ using constant centered scalar labels. We have $\sum m_i p_i^2=0$ by the null basis. Every leading inner length is a common multiple of $\pm(p_i-p_j)$ and the scaled force vanishes on $p$ by the zero first row of $L_0$. The three edge forces along this scalar label are equal up to signs after cyclic orientation and multiplication of each body equation by its mass. Thus the squared differences have real ratios, since each edge force is a common factor times $\pm m_i m_j/(p_i-p_j)^2$. Three nonzero complex numbers summing to zero whose squares have real ratios lie on the same real line. After a common rotation all $p_i$ would be real by centering, contradicting the null condition.

**The partial derivative $b_P$ at the limit is nonzero.** For the three edge rows $(\alpha_i,\beta_i)$ of label differences use slopes $h_i=\beta_i/\alpha_i$. All $\alpha_i$ are nonzero since $Q_0=0$ and all three squares are nonzero. The slopes are distinct by independence of any two edge directions. Let $s_i$ be the product of the endpoint masses times $\alpha_i^2$ times the limiting rescaled inverse cube. Then $\sum s_i=\sum s_i h_i=0$ by $b_0=a_0=0$. Now
$$
             b_P=-\frac32\sum_i s_i/(P_0+2R_0 h_i).
$$
Vanishing would imply that a reciprocal of a nonconstant affine function agrees with an affine function at three distinct finite arguments, impossible by clearing the denominator.

### The actual clock

Set $l=\min(c,1/2)$ and $\Delta=\min\{\nu_x(P-P_0 R/R_0),\nu_x Q\}>0$. We have $a,b=O(x^\Delta)$ and $B=O(x^l)$ by the first and last equations of (1). Indeed $B_{11},B_{22}=O(k)$, so the last equation at 11 gives
$$
               B_{21}=k R_0/2+o(x^l),\qquad
               B_{12}=3k R_0/2+o(x^l).
$$
Here $N_{11,0}=R_0 f_0$ and $DN_{11}=o(x^c)$. We have $N_{12}=O(x^{\min(\Delta,2l)})$ and $B_{22}=o(x^l)$.

Project $x^{-1}Du,x^{-1}Dv$ onto $x^{-1}u,x^{-1}v$. The resulting Gram matrix is $B^\mathsf T G^{-1}B$. Its entry 22 is $o(x^{2l})$ since $(G_0^{-1})_{11}=0$. The orthogonal complement has dimension one, and the remaining 11 entry tends to $R_0 f_0\ne0$. Thus the remaining 22 entry is the square of the remaining 12 entry divided by the remaining 11 entry. We get
$$
                 N_{22}=o(x^{2l})+O(x^{2\Delta}).
$$
By (1), $R b+Q a$ has the same estimate and $P b-Q f=O(x^{2l})$. Since $b_P\ne0$ and $b$ vanishes on the scaling line, these estimates require $\Delta\ge 2l$. In particular $b=o(x^{2l})$.

Subtracting the mixed equations for $B$ in (1) now gives
$$
             Q f=(c+1/2) R_0 k^2+o(x^{2l}),\qquad
             V=-Q f/2+o(x^{2l}).                               \tag{3}
$$
The second equation uses (2) expanded about the scaling line. Since $V$ has order one, (3) forces $c=1/2$.

Use the physical time primitive as $x$, replacing the previous $x$ by a nonzero constant times $x(1+o(1))$. Indeed $x'=x^{-1/2}k$ has nonzero limit. The reciprocal time differential integrates without logarithms. Reapply (1)–(3) with this parameter, so $k=\sqrt{x}$ and the new leading constants absorb the coordinate change. The exponent $d$ is unchanged. In particular
$$
      Q f=R_0 x+o(x),\quad a=-3x/4+o(x),\quad
      U=-R_0/2,\quad N_{12}=3 R_0 x/4+o(x).
$$
The formula for $a$ follows by substituting $V=-Q f/2+o(x)$ into (2). For $N_{12}$ use (1) and $B_{12}\sim3\sqrt{x}R_0/2$.

### A nondegenerate frame from two positions and a velocity

In the rest of this proof write a dot or $\mathcal E$ for the Euler derivative $x\partial_x$ and use fresh vector letters
$$
 X=x^{-1/2}u,\qquad Z=x^{-3/2}v,\qquad
 Y=x^{1/2}u',\qquad J=x^{-1/2}v'.
$$
These letters replace the previous matrix names. Put $R=X\cdot Z$, $H=Z^2=Q/x$, $N=Y^2$, $\rho=Y\cdot Z$, $\eta=X\cdot J$. Let $A=a/x$ and $B=b/x^2$. The equations become
$$
 \begin{aligned}
 \dot X&=Y-X/2,&\dot Y&=Y/2-A X-fZ+x^{3/2} F_u,\\
 \dot Z&=J-3Z/2,&\dot J&=-J/2-BX-AZ+x^{1/2} F_v .
 \end{aligned}                                                     \tag{4}
$$
Here $F_u,F_v$ are the outside accelerations on the respective columns. By (3) the Gram entries of $X,Z,Y$ have limits
$$
 G_*=\begin{pmatrix}
          0&R_0&0\\ R_0&R_0/f_0&R_0/2\\ 0&R_0/2&R_0f_0
      \end{pmatrix}.
$$
This matrix is nonsingular. Moreover $J$ has limiting products $3R_0/2,3R_0/(2f_0),3R_0/4$ against these three vectors, respectively. Thus $J-3Z/2$ tends to zero in this frame. The term $x^{3/2}F_u$ tends to zero too. In the original moving frame, $X,Z,Y$ have orders at least $-d-1/2,-d-3/2,-d-1$ respectively. Pairing with each one proves the claim, since $F_u=O(x^{2d})$ there.

Equations (4) therefore give a bounded derivative matrix for the frame $X,Z,Y$. Its limiting action $S$ sends
$$
         X\mapsto Y-X/2,\qquad Z\mapsto0,\qquad
         Y\mapsto Y/2+3X/4-f_0 Z.
$$
Its eigenvalues are $0,\pm1$, and it is skew for $G_*$. In particular $X$ is not an eigenvector. On a vector with leading coefficient $b$ at order $j$ in this frame, the dot derivative has coefficient $(j+S)b$. This is a statement about a moving basis of the reduced field, without any assertion of single-valued inertial coordinates.

Let $W=x^{1/2+2d}w$. The scalar $T=X\cdot W$ is a unit, by the leading nonzero pairing of $u,w$, and $W^2=O(x^{1+4d})$. We have
$$
 (\mathcal E-3/2-2d)(\mathcal E-1/2-2d)W
        =x^{5/2+2d}w''=O(x^{1+3d})
$$
in this new frame by the same pairings. If $W$ had negative order its leading vector would be null and orthogonal to $X$, hence a multiple of $X$. It would also be an eigenvector of $S$, because the two possible eigenvalues at this order differ by one and are positive, with at most one in the spectrum. This is impossible. Thus $W$ has order zero and its limit is an eigenvector with eigenvalue $1/2+2d$ or $3/2+2d$. This forces
$$
             d=1/4,\qquad \dot W=W+o(x^{1/4}).
$$
For the second assertion apply $\mathcal E-2$ to $\dot W-W$. There is no indicial root in $[0,1/4]$. In particular $Z\cdot W\to0$ and $Y\cdot W\to-T_0/2$.

### The first remote force is nonzero

Write $b_i=(x^d r_{i4})_0^{-1}$, $P_*=m_4\sum_{i\le3} m_i b_i$. Thus $b_i^2=-1/(2T_0 p_i)$ with the centered null labels from (2). We claim $P_*\ne0$.

To verify this sign issue normalize $p_i$ by a common factor so that their real and imaginary parts are orthonormal centered labels for the mass product. Then, for $T_m=\sum_{i\le3}m_i$,
$$
       \operatorname{Re} p_i\overline p_j=\delta_{ij}/m_i-1/T_m .
$$
For $j,k$ complementary to $i$ the smaller angle between $p_j,p_k$ is $\pi-\theta_i$ with $0<\theta_i<\pi/2$ and
$$
            \tan\theta_i=m_i\sqrt{T_m/(m_1m_2m_3)} .
$$
This follows from the displayed real products. The three centered vectors $m_i p_i$ sum to zero and are noncollinear, so $\sum\theta_i=\pi$. For the three signed inverse roots $b_i$, the smaller angle between $b_j,b_k$ is either $(\pi-\theta_i)/2$ or $(\pi+\theta_i)/2$. If $\sum m_i b_i=0$ their three angles must sum to $2\pi$, which requires the larger choice in all three cases. By the sine rule the three magnitudes $m_i |b_i|$ would be proportional to $\cos(\theta_i/2)$. But they are proportional to $(m_i^5/(T_m-m_i))^{1/4}$, strictly increasing with $m_i$, whereas $\cos(\theta_i/2)$ decreases. Thus the masses would all be equal. In that case the three limiting scaled inner reciprocals sum to zero. Their cubes have sum three times their nonzero product. The trace of $L_0$ is twice the common mass times this sum, contradicting nilpotence.

In the null label basis $F_v$ is the gradient of the exterior potential in $u$. Therefore
$$
 x^{1/2}F_v=-\frac{P_*}{2T_0} x^{1/4} W+o(x^{1/4}),
 \qquad x^{3/2}F_u=o(x^{1/4}).                              \tag{5}
$$
Indeed each summand of the first force has vector $w-p_i u-q_i v$, multiplied by $m_i m_4 p_i/r_{i4}^3$. The leading coefficient uses $p_i b_i^3=-b_i/(2T_0)$. Now the $J$ equation also makes $B$ bounded with limit zero.

### Two evaluations of the first coefficient

Write $p=P_*/R_0$. We compare coefficients at $0<j\le1/4$ in increasing order on the Puiseux lattice. For $j<1/4$ replace $p$ by zero in the coefficient equations. At each stage assume earlier changes in the scalar entries under consideration vanish. Write $r,h,t$ for the relative coefficients of $R,H,T$ at this order, and set
$$
               s=f_0 [Z\cdot W]_j/T_0,\qquad b=f_0[B]_j .
$$
Here $[\,]_j$ extracts the coefficient of $x^j$. The shape differs from the scaling line by $O(x)$ by (3). Thus $f=f_0(R/R_0)^{-3/2}+O(x)$ and $A=-3H f/(4R)+O(x)$ by (2) and $b_{\rm force}=x^2 B$, where $b_{\rm force}$ denotes the original upper right entry of $L$. Expansion of $V=-xHf/2+O(x^2)$ gives
$$
                           h-3r/2=2p.                            \tag{6}
$$
Since $X^2,X\cdot Y=O(x)$, differentiating $X\cdot Y$ and $Y^2$ gives $N=fR$ and $\dot N=N-2 f\rho$ through this order. Therefore
$$
     [\rho]_j/R_0=(j+2)r/4,\qquad
     [\eta]_j/R_0=3(j+2)r/4 .
$$
The latter follows by differentiating $R$. Subtract the equations of $\eta,\rho$ from (4). Through this order $(\mathcal E+1)(\eta-\rho)=fH-P_*x^{1/4}/2$. Hence
$$
                  (j+1)(j+2)r=3p.                              \tag{7}
$$

Put $M=Y\cdot W$. Equations (4) give $[M]_j/T_0=(j-1/2)t$ and
$$
                 s=(2j-j^2)t+3(h-5r/2)/4.                     \tag{8}
$$
Use next the square of $W$ in the frame $X,Z,Y$. Since $W^2=O(x^2)$ and $X^2,X\cdot Y=O(x)$, we have
$$
 \frac{2T(Z\cdot W)}R-\frac{HT^2}{R^2}
             +\frac{(M-\rho T/R)^2}{N}=O(x).
$$
The resulting equation is
$$
                      2s=h+2jt-(5/2+j/2)r.                    \tag{9}
$$

Finally calculate $b$ in two ways. By (4), $[J\cdot W]_j=(j+1/2)[Z\cdot W]_j$. The $J\cdot W$ derivative now gives the first equality below. For the second use $\zeta=Z\cdot J=(3H+\dot H)/2$ and $\dot\zeta=J^2-2\zeta-B R-A H$ through the indicated order. The omitted force terms vanish by (5), $W^2\to0$ and $Z\cdot W\to0$. Also $J^2=9H/4+3\dot H/2$ through this order because $(J-3Z/2)^2$ is quadratic in the departures from the initial data. For this last assertion the frame coordinates of $J$ have no earlier departure. Its products with $X,Z$ are $\eta,\zeta$, and the one with $Y$ is determined by differentiating $\rho$ in (4). Then
$$
             b=(1-j^2)s,\qquad
             b=(3/4-j-j^2/2)h-15r/8.                           \tag{10}
$$
For $0<j<1/4$ equations (6)–(9) force $r=h=t=s=0$ since $j(1-j)\ne0$. All the other coefficients just used then vanish, including $b$. This verifies the induction hypothesis at the next order. For $j=1/4$ the same equations require
$$
               r=16p/15,\quad h=18p/5,\quad t=-8p/5,\quad s=0.
$$
Equation (10) gives both $b=0$ and $b=-5p/16$. This contradicts $P_*\ne0$. The nilpotent case is excluded as well.

[check_star_slow.py](check_star_slow.py) checks the first variation of the Gram, center, and velocity equations by coefficient extraction. The bounds, the sign of $P_*$ and the change of clock are mathematical arguments.
