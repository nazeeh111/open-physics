# Scalar limiting force at a maximal star

For clarity, the common inputs here are the unit projection and coefficient equations of [the star reduction](star-reduction.md), valid without genericity, the [finite velocity argument at real rank at least two](../two-modes.md) and [the two-vector frame](curve-two.md). The two independent leading vectors at this pole already give the required nonzero Gram minor. No algebraic independence of masses is used.

Assume the [maximal-star hypotheses](star-reduction.md) with three inner units and limiting force $L=\lambda\,\mathrm{Id}$. The inner masses are arbitrary and positive. We exclude this branch by considering signed phases first, then the small frequency of an equilateral triple. The singular value of interest is a half-integer exponent, where the first nonlinear change in the inner potential has the same order as the external field.

## Normalizations

Use [the angular projection](equal-star.md), which for scalar force uses only the projection and the common eigenvalue. It gives $U|\mathbf L|^2=U^3/\lambda$ and therefore $\lambda>0$. All three signed inverse cubes are equal. Take the sum of the inner masses to be one, and scale the common inverse cube to one by a positive real similarity. Then $\lambda=1$, $s^2=-1/4$ in the notation of [the reduction](star-reduction.md), and all three signed lengths are cube roots of unity. Since the inner potential is positive real at the limit, either all equal one, or one equals one and the others are conjugate primitive cube roots with equal mass products. In the latter case the three signed lengths sum to zero. The Gram has rank one as the three lengths obey a signed linear dependence.

Use the formal inertial frame of [the cycle proof](cycles.md). The resonant skew coefficient at order one is absent by $w'=O(z^2)$ for the outer displacement in the original frame, established in the star reduction. Take null coordinates with square $xy+h^2$ and $w^+_0=1$ after a constant scaling. A constant rotation about the minus null line removes the limiting normal component of $w$. The exterior terms in the inner and outer equations start at orders $1,3,2$ or higher on minus, plus and normal components respectively. In the inertial frame $w$ is bounded, $w^+=1+O(z^3)$ by the outer equation. Inner components now have the form
$$
                 (z^{-2}a_i(z),\,z^2 b_i(z),\,O(z^2)).
$$
Indeed the bounded leading force is scalar and the indicial roots for each component are $\pm2$. The original bounds preclude the negative root on the plus and normal components. No root below two can be forced there by earlier terms, since the internal matrix acts on labels and the remote normal force, even from an initially $O(z^{-1})$ normal component, has order at least two. This also justifies the claimed component orders after the constant normal adjustment.

Write edge differences in order $12,13,23$, directed from the lower to the higher index. The leading minus differences $a$ may be normalized by rescaling the parameter $z$, choosing the edge $12$ of limiting length one. In both signed cases $a=(1,\xi,\xi-1)$ with $\xi=(1+i\sqrt3)/2$ up to conjugation. For the all-one case $b=\bar a$ since the limiting squares are $a_e b_e=1$. Indeed $a_{13}=t$, $1/t-1=1/(t-1)$ gives $t^2-t+1=0$. For the conjugate signed case the rank-one Gram forces $b=a$ and $t$ is one of the square roots of the appropriate limiting square with $(t-1)^2$ equal to the other. Both leading minus triangles in the complex plane are therefore equilateral. Denote their centered vertices by $p_i$.

Let $c_i$ be the coefficient of $z$ in the outer reciprocal $1/r_{i4}$. Then $c_i^2=-1/p_i$ and $S=\sum m_i c_i$ satisfies
$$
                      S=0\quad\Longrightarrow\quad m_1=m_2=m_3 .       \tag{1}
$$
To see this, put $r_i=|p_i|$ and let $\alpha_i$ be the smaller angle between $p_j,p_k$. The angles are in $(0,\pi)$ with sum $2\pi$ because the weighted center is inside the triangle. The angle between $c_j,c_k$ is either $\alpha_i/2$ or $\pi-\alpha_i/2$. If the weighted sum vanishes these angles must also sum to $2\pi$, forcing the larger choice in each case. Applying the sine rule to both zero sums shows $r_i^{3/2}$ is proportional to $\cos(\alpha_i/2)$. But $\cos\alpha_i=(r_j^2+r_k^2-1)/(2r_jr_k)$ is strictly increasing in $r_j$ at fixed $r_k$, since $r_k<1$. Comparison of two indices therefore forces all three radii equal. The barycentric coordinates of the center are equal, proving (1). For equal inner masses the [separate order-three argument](equal-star.md) already excludes this branch. We henceforth have $S\ne0$.

## Linearized force

In an edge column the first two differences determine the third by subtraction. Write
$$
 M(v)=\begin{pmatrix}
  (1-m_3)v_{12}+m_3v_{23}&m_3(v_{13}-v_{23})\\
  m_2(v_{12}-v_{23})&(1-m_2)v_{13}+m_2v_{23}
 \end{pmatrix},\qquad L_1=M(a/b),\quad L_2=M(b/a).
$$
Quotients and powers of edge columns are entrywise. To see the equations on these columns let $D=z\partial_z$. The inner accelerations use $(D-2)^2 a(z)$ and $(D+2)^2 b(z)$ on the left, with $4M(r^{-3})a(z)$ and $4M(r^{-3})b(z)$ on the right, plus the corresponding exterior terms. The minus exterior term starts above one and the plus term at one. Thus the matrix at relative order $j>0$ is
$$
 \begin{pmatrix}
    (j^2-4j+6)\mathrm{Id}&6L_1\\
    6L_2&(j^2+4j+6)\mathrm{Id}
 \end{pmatrix}.                                                  \tag{2}
$$
This uses the derivative of $(a_e b_e)^{-3/2}$ on its branch, whose constant value is one.

When $b=a$ the two matrices are identities and the determinant is $j^4(j^2-4)^2$. Otherwise put $\eta=\sum_{i<j\le3}m_i m_j$. The product $L_1 L_2$ has eigenvalues $1,1-3\eta$, by its trace and determinant. The determinant of (2) is
$$
                  j^2(j^2-4)(j^4-4j^2+108\eta).               \tag{3}
$$

Write $\Phi=\sum m_i m_4/r_{i4}$ and $V=U_{\rm inner}+I_{\rm inner}/2$. Through order $0<j\le3/2$ the center and two constant invariants give
$$
             \mu [w^2]_j=4\Phi_j/j^2,\qquad
             V_j=-(1+2/j^2)\Phi_j.                             \tag{4}
$$
Indeed $\mu (w^2)''=-\Phi+O(z^3)$ by the displacement equation and bounded inner squares. The derivative of $V$ in each inner squared length vanishes at the limit. Since $\Phi_1=m_4 S\ne0$, (4) requires an inner correction at or before $1/2$. Thus $b=\bar a$.

At the first correction $j\le1/2$ take the two edge variations $A,B$. Put $\gamma=6/(j^2+4j+6)$. Then $B=-\gamma L_2 A$ and $A$ is on the second eigenspace of $L_1 L_2$. Define $\langle X,Y\rangle=\sum m_i m_j X_e Y_e$ on edge differences, the bilinear centered mass product. Both $L_1,L_2$ are symmetric for this product, with $L_2 a=b$ and $L_1 b=a$. Thus $A$ is orthogonal to $b$, and $L_2 A$ to $a$. In particular $Z=\langle A,L_2 A\rangle\ne0$. Otherwise $A$ would be proportional to $a$, since $L_2 A\ne0$ by (3), whereas $\langle a,b\rangle=\eta>0$. For $D_e=b_e A_e+a_e B_e$ we have
$$
 \sum m_i m_j D_e^2=(1-2\gamma+\gamma^2(1-3\eta))Z
                     =\frac{2j^2}{j^2+4j+6}Z\ne0 .
$$
The coefficient of $V$ at order $2j$ is $3/8$ times this sum. Hence (4) forces
$$
               j=1/2,\qquad \eta=5/576,\qquad \gamma=8/11.     \tag{5}
$$
Equation (3) has no other root in $(0,1]$, so no intermediate powers enter before order one.

## Order three halves

Take the largest mass first, put $u=m_2+m_3,\ f=m_2/u,\ g=m_3/u,\ \mu_*=ufg$. Then $u\le2/3$ and
$$
 \eta=u-u^2(1-fg),\qquad 0<u<9/1000,\qquad 0<u-\eta\le u^2 .
$$
The second assertion follows from $u(1-u)\le\eta$ on the stated interval. Relabeling in the all-one triangle only changes the choice of orientation and scale. In fact $a$ can be normalized also after placing the largest mass first. Let $q_i=\bar p_i$. Choose $A_{12}=-g q_3,\ A_{13}=f q_2$. This nonzero choice is orthogonal to $b$ since the latter product is $m_2 A_{12}q_2+m_3 A_{13}q_3$. It fixes the first correction up to a common nonzero amplitude. In coefficient formulas divide corrections at $j$ by this amplitude to the power $2j$. Thus $m_4$ acquires the same common factor at orders one and three halves after accounting for the order-half change in the outer forces. If the free amplitude multiplying $A$ is $\alpha\ne0$, put $t_i=m_4c_i/\alpha^2$. Put
$$
             \tau=-\frac1{8\mu_*}\sum m_i m_j D_e^2 .
$$
Equation (4) at one gives $\sum m_i t_i=\mu_*\tau$ and hence $t_i=\mu_*\tau c_i/S$.

Here are the formulas used in [check_star_scalar.py](check_star_scalar.py). For edge data $Y$ write
$$
 \mathcal L(Y)=((1-m_3)Y_{12}+m_3(Y_{13}-Y_{23}),\
                (1-m_2)Y_{13}+m_2(Y_{12}+Y_{23})).
$$
Put $Q_e=15 D_e^2/8-3 A_e B_e/2$. The right sides for (2) at order one are
$$
 \begin{aligned}
 F&=\mathcal L(4a Q-6A D),\\
 G&=\mathcal L(4b Q-6B D)
        +4(t_2/p_2-t_1/p_1,\ t_3/p_3-t_1/p_1).
 \end{aligned}
$$
The last term is the plus component of the exterior acceleration, using $c_i^3=-c_i/p_i$. For right sides $F,G$ let $A_2,B_2$ be the solution of (2) at one and define
$$
        C(F,G)=\frac3{4\mu_*}\sum m_i m_j D_e(b_e A_{2,e}+a_e B_{2,e}).
$$
Let $H$ be $C(F,G)$ with the exterior term omitted, plus
$$
       \frac1{\mu_*}\sum m_i m_j D_e(3 A_e B_e/4-5D_e^2/16).
$$
This uses the second and third coefficients $3/8,-5/16$ in $(1+y)^{-1/2}+(1+y)/2$. Let $\chi_i=C(0,v_i)$ for $v_1=(-1,-1), v_2=(1,0),v_3=(0,1)$. Let $A_i^c$ be the centered label entries of the variation $A$. The exterior potential coefficient at $3/2$ is $-\sum m_i t_i A_i^c/(2p_i)$ since the first relative correction of each outer square is $A_i^c/p_i$. Since the first derivative of $V$ vanishes, its order-$3/2$ coefficient involves only the first two relative corrections. Division by $\alpha^3$ and substitution into (4) give
$$
       S H+\tau\sum_i c_i\frac{u Z_i}{p_i}=0,\qquad
           Z_i=\frac{4\mu_*\chi_i-(17/18)m_i A_i^c}{u}.          \tag{6}
$$

We use bounds uniform over both light masses, including as their ratio tends to zero. In (2) at one the block elimination uses $33\mathrm{Id}-36L_1 L_2$ with determinant $99/16$ by (5). Every entry in $\tau,H,Z_i$ is polynomial in $u$ and $x=f-g$ with coefficients in $\mathbb Q(i\sqrt3)$. For division by $\mu_*$ use $m_i m_j D_e/\mu_*$, canceling $g$ in $D_{12}$ and $f$ in $D_{13}$. The third weight is $u D_{23}$. The numerators in $Z_i$ are divisible by $u$ before imposing (5). The script verifies these cancellations and uses $\det(33\mathrm{Id}-36L_1 L_2)=99/16$ only on the required mass relation.

Substitute $u=5/576+y/81$. Then $|x|\le1,\ |y|\le9/1000$. For each polynomial sum the absolute values of all nonconstant real coefficients weighted by $(9/1000)^{\deg_y}$, and do the same separately for the coefficients of $i\sqrt3$. These rational bounds give
$$
      |\tau|<0.008,\quad 0.043<|H|<0.045,\quad |Z_i|<0.052 .
$$
Finally $\sqrt3\,u/2\le |p_1|\le u$ by the angle $\pi/3$, and $|p_2|,|p_3|\ge1-u$. Thus $|c_i/c_1|<1/10$ for $i=2,3$, and $|u/p_i|<2$ for all three. After division by $c_1$ the first term of (6) has modulus greater than $(1-u-u/10)\,0.043$. The second has modulus below $3\cdot2\cdot0.008\cdot0.052$. This contradiction excludes the last scalar case.

Run `python3 -B check_star_scalar.py`. The comparisons use rational squared moduli. Floating-point numbers printed by the script are for readability only.
