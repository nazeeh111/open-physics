# Four maximal poles on a spatial distance curve

Suppose a four-body spatial Newtonian constant-inertia orbit has one-dimensional signed distance closure. At a place with four maximal poles the two exceptional lengths are disjoint and bounded by [the two-zero argument](curve-two.md). Label the two exceptional edges $A=12,B=34$.

**Proposition.** Both exceptional lengths tend to nonzero constants. If all four masses are distinct, the conserved quantity $\mathcal J=U\,|\mathbf L|^2$ at the orbit, with $\mathbf L$ its barycentric angular momentum, must belong to a finite set determined by the exceptional pair partition. For algebraically independent mass ratios, a nonconstant distance curve cannot have only poles of this type.

The argument adapts [Mitra and Cao's binary cycle idea](https://github.com/am610/SAARI/blob/21839197f0655d19de8b1946da9b9667c884da37/manuscript/main.tex#L12350-L12654) to three dimensions. The cases of slow drift and rotation of the limiting plane require additional treatment here.

## Notation and leading equations

Use the same valuation and moving frame as in [the two-zero argument](curve-two.md). Put
$$
 \begin{gathered}
 u=q_2-q_1,\quad v=q_4-q_3,\quad
 w=\text{center of }34-\text{center of }12,\\
 M_A=m_1+m_2,\quad M_B=m_3+m_4,\quad
 \mu_A=m_1m_2/M_A,\quad\mu_B=m_3m_4/M_B,\quad
 \mu=M_A M_B/(M_A+M_B),\\
 P=u^2,\quad Q=v^2,\quad W=w^2,\qquad
 \Omega_A^2=M_A/r_{12}^3,\qquad \Omega_B^2=M_B/r_{34}^3 .
 \end{gathered}
$$
The crossing vectors $d_{ij}=q_j-q_i$ for $i=1,2$ and $j=3,4$ are
$$
   d_{ij}=w+\alpha_i u+\beta_j v,\qquad
   \alpha=(m_2,-m_1)/M_A,\quad\beta=(-m_4,m_3)/M_B.
$$
The equations are
$$
 \begin{split}
  u''&=-\Omega_A^2 u+F_A,\quad v''=-\Omega_B^2 v+F_B,\\
  \mu_A F_A&=-\sum m_i m_j \alpha_i d_{ij}/r_{ij}^3,\quad
  \mu_B F_B=-\sum m_i m_j \beta_j d_{ij}/r_{ij}^3,\quad
  \mu w''=-\sum m_i m_j d_{ij}/r_{ij}^3.
 \end{split}                                                       \tag{1}
$$
The three external expressions are $O(z^2)$ for $z$ the reciprocal of a maximal length. The inertial radial identity is
$$
             P'''+\Omega_A^2 P'=2(u\cdot F_A)'+4u'\cdot F_A,       \tag{2}
$$
and likewise for $Q$. The frequency in (2) is the variable coefficient.

Write $u_*=(zu)_0$ and likewise for the other vectors. These three leading vectors are null and span a nondegenerate plane by [the rank-two calculation](curve-two.md). Let $h=z^\gamma,\ \sigma=(h z'/z)_0,\ S=(h\Omega)_0$ where $\Omega$ denotes the skew frame rate. The leading acceleration matrix is $D=(S-\sigma)(S-(1+\gamma)\sigma)$, with scalars denoting multiples of the identity.

If one exceptional length vanished, both would vanish with a common order $e>0$ and their ratio would tend to a negative real number by the potential. We have $\gamma=3e/2$. Indeed at least one of $u_*,v_*$ is nonzero, forcing $\gamma\ge3e/2$ in its equation. Strict inequality would give $D=0$ on the plane, impossible for $\gamma>0$. If $\sigma=0$ then $D$ is symmetric and its eigenvalues on the two null lines must agree, since the lines pair nontrivially. This is impossible by (1), because $D w_*=0$ and the two nonzero frequency coefficients have negative real ratio. If $\sigma\ne0$, multiply (2) by $h^3$ and compare at order $2e$. The right side has order at least $1+2\gamma>2e$. The left side gives
$$
        (2e-\gamma)(2e-2\gamma)\sigma^2+(h^2\Omega_A^2)_0=0 .
$$
Likewise for $B$, contradicting the negative ratio. This proves both lengths are units. Therefore $\gamma=0$ by bounded coefficients and the nondegenerate plane. Denote the limiting frequency squares by $a,b$.

Write $s_{ij}= (z^2r_{ij}^2)_0$ and
$$
       C=\sum_{i,j} m_i m_j/(z r_{ij})_0 .
$$
Each $s_{ij}\ne0$. For a null leading vector $x$ spanning one of the two null lines, $x\cdot Dx=0$ implies that the axial vector of the skew matrix $S$ is orthogonal to $x$. This follows by writing $S$ as the cross product by a vector $p$, since $x\cdot S^2x=(p\cdot x)^2$. Thus $S$ preserves the limiting plane and the two null lines. This applies to each of $u_*,v_*,w_*$ by (1).

## Coinciding normalized centers

Suppose $w_*=0$. Then $u_*,v_*$ are independent. Define $R=u\cdot v\sim R_{-2}z^{-2}$, so $s_{ij}=2\alpha_i\beta_j R_{-2}$. Both $\mu_A u\cdot F_A$ and $\mu_B v\cdot F_B$ have coefficient $-C/2$ at order one.

We first show that $C=0$. Suppose to the contrary $C\ne0$.

If $\sigma\ne0$, write $(zu')_0=\sigma j_A u_*$ and $(zv')_0=\sigma j_B v_*$. The opposite eigenvalues of $S$ give
$$
          j_A+j_B=-2,\qquad a=-\sigma^2 j_A^2,\quad b=-\sigma^2 j_B^2.
$$
Since $w,w'$ have order greater than $-1$, the derivative of $w'^2$ has order greater than one. Hence $w'^2$ is constant through order one. The identity $W''=2w'^2+2w\cdot w''$ shows $W$ is also constant through order one. Neither $P$ nor $Q$ can have a first nonconstant term of order $0<j<1$. Inertia would require both at the same order, but (2) would require $j^2=j_A^2=j_B^2$, which is impossible. At order one put $p=\mu_A \sigma^2 P_1,\ q=\mu_B\sigma^2 Q_1$. Then
$$
           p+q=0,\qquad
        (1-j_A^2)p=-(1+2j_A)C,\qquad
        (1-j_B^2)q=-(1+2j_B)C .
$$
Elimination gives $-6(j_A+1)^2 C=0$. For $j_A=-1$ the second equation itself gives $C=0$.

If $\sigma=0$, the limiting derivatives are $(zu')_0=\lambda u_*$ and $(zv')_0=-\lambda v_*$ for nonzero opposite eigenvalues of $S$. Thus $a=b=-\lambda^2$. Write $z'/z\sim s z^\eta$ with $\eta>0$. Differentiation raises scalar orders by $\eta$, after removal of constants. In (2) the coefficient of $z$ on the right, after multiplying by $\mu_A$, is $-2\lambda C$. For $B$ it is $2\lambda C$. Consequently $\eta<1$ and $P-P_0,Q-Q_0$ both have order $j=1-\eta$ with
$$
             \mu_A P_j=\frac{2C}{\lambda j s}=-\mu_B Q_j .
$$
Write $\Delta=P_j/P_0-Q_j/Q_0$. It is nonzero since $Q_0/P_0$ has positive real cube, as $a=b$. For $K=u'\cdot v-u\cdot v'$ we have
$$
       K\sim 2\lambda R,\qquad
       K'=(\Omega_B^2-\Omega_A^2)R+O(z).
$$
Comparison gives $j=\eta=1/2$ and
$$
             -4\lambda s=\tfrac32 a\Delta,\qquad
        s^2=\frac{3C}{2}\left(\frac1{\mu_A P_0}+\frac1{\mu_B Q_0}\right).
$$

In this slow case $w$ is bounded. Otherwise $w''=O(z^2)$ would force its leading term onto the axis of $S$, which is nonisotropic and contradicts bounded $W$. Any nonzero constant term of $w$ is also on that axis, so $w\cdot w''=o(z^2)$ by the outer force in (1). Furthermore $w'=O(z^{3/2})$. Otherwise its leading term has order $k<3/2$ on the axis, and the derivative of its square has order $2k+1/2<k+2$ in contradiction to $2w'\cdot w''$. Here the order $k$ is positive since the leading constant of $w$ is on the axis. We conclude $W''=o(z^2)$, hence $W-W_0=o(z)$.

The coefficient at order one of
$$
       V=m_1m_2/r_{12}+m_3m_4/r_{34}
                      +\tfrac12 a(\mu_A P+\mu_B Q)
$$
must therefore be $-C$ by potential and inertia. But its two partial derivatives vanish at $P_0,Q_0$. The quadratic terms at order one give instead
$$
           V_1=\frac{3a}{8}\mu_A P_j\Delta=-4C .
$$
This excludes $C\ne0$ also for slow drift.

The two diagonals of the array of leading crossing squares have opposite real phases after common rescaling. Thus $C=0$ requires cancellation of the two weighted reciprocal magnitudes within each diagonal. Equivalently, with $x_i=m_i/\sqrt{|\alpha_i|}$ and $y_j=m_j/\sqrt{|\beta_j|}$, one has $x_1 y_3=x_2 y_4$ and $x_1 y_4=x_2 y_3$. This forces equal masses within each binary. Hence coinciding normalized centers cannot occur for distinct masses.

## Different normalized centers

Now $w_*\ne0$. By (1), $D w_*=0$ and every nonzero leading binary vector must lie on the opposite null line. The eigenvalues of $S$ are $0,\sigma,-\sigma$ with $\sigma\ne0$. On relabeling the pairs assume $u_*\ne0$. We have
$$
         a=-4\sigma^2,\qquad (zu')_0=-2\sigma u_*,\qquad
         (zw')_0=0 .
$$
Likewise $b=-4\sigma^2$ if $v_*\ne0$. As earlier $w'$ has order at least one. A first order below one would have to be zero on the axis, impossible by $(w^2)''$ at order zero. The center radial equation gives
$$
                \mu W''=-C z+o(z),\qquad
                \mu W_1=-C/\sigma^2.                            \tag{3}
$$
Indeed $w\cdot d_{ij}$ has leading coefficient $s_{ij}/2$ at order $-2$ since the binary vectors are parallel or zero at leading order. In particular $W$ has no earlier variation.

Write $X=u_*\cdot w_*\ne0,\ Y=v_*\cdot w_*$ and
$$
 C_A=\sum\frac{m_i m_j}{(z r_{ij})_0}
                 \frac{\alpha_i X}{\alpha_i X+\beta_j Y},
       \qquad C_B=C-C_A .
$$
The leading crossing squares are $2(\alpha_i X+\beta_j Y)$. The two scalar products $\mu_A u\cdot F_A,\mu_B v\cdot F_B$ have coefficients $-C_A/2,-C_B/2$ at order one. As $a=-4\sigma^2$, the first binary has no free radial exponent below one. Neither can the second by inertia. Equation (2) at one now gives
$$
  \mu_A \sigma^2 P_1=-C_A,\qquad
             \mu_B(\sigma^2+b) Q_1=3 C_B.                        \tag{4}
$$
If $v_*\ne0$, then $b=a$, so (3)–(4) and inertia force $C=0$. If $v_*=0$, then $C_B=0$. For distinct masses $C\ne0$ in that case, since the two rows of the array have opposite real phases and within each row cancellation would require $m_3=m_4$. Thus $\mu_B \sigma^2Q_1=2C\ne0$ by (3), and $b=-\sigma^2$. We have proved
$$
            a=-n_A^2\sigma^2,\quad b=-n_B^2\sigma^2,\qquad
               (n_A,n_B)\in\{(2,2),(2,1)\}.                       \tag{5}
$$

### The angular invariant in three dimensions

For clarity, remove the variation of the complex orthogonal frame formally. After an analytic coordinate change tangent to the identity the physical derivative on scalars is exactly $\sigma z\,d/dz$. Indeed one integrates the regular part of the time differential after subtracting $d z/(\sigma z)$ and exponentiates it. The leading $S$ has null eigenvectors $e_+,e_-$ of eigenvalues $\sigma,-\sigma$ normalized by $e_+\cdot e_-=1$, and a unit normal $n$. On formal Puiseux series an orthogonal frame change with identity leading term puts $\Omega$ equal to $S$. To justify this, at positive order $j$ a change $\exp(z^j T)$ for skew $T$ removes the coefficient by solving the linear equation with operator $j\sigma\,\mathrm{Id}+\operatorname{ad}_S$ on skew matrices. Its eigenvalues are $j\sigma,(j-1)\sigma,(j+1)\sigma$ by the cross-product description. At $j=1$ only a possible generator proportional to cross product by $e_-$ remains. This generator sends $w_*\parallel e_+$ to a nonzero axis vector. The order-zero axis coefficient of $w'$ would equal precisely this contribution, since $S$ kills the axis and all earlier frame coefficients have been removed. But $w'=O(z)$. Thus the resonant coefficient vanishes. The induction is on a fixed discrete lattice of powers. Formal expansions suffice for coefficient comparison.

Multiply the $e_+,e_-$ components by $z,z^{-1}$ respectively, and leave the axis component unchanged. This is a bilinear isometry and converts $\nabla$ to ordinary differentiation. In these coordinates $w$ is bounded and $w'=O(z)$. Indeed the vector force has components of orders at least $3,1,2$ on $e_+,e_-,n$, respectively, and the scalar equation for $w$ gives boundedness and vanishing derivative in each component. The same force orders hold for the exterior terms on $u,v$. For a binary with index $n_i$, its two null components have orders $n_i,-n_i$ and its axis component has order at least $n_i$. For index two the $e_-$ coefficient of order $-2$ is nonzero by definition. On $e_+$ and the normal the only permissible first exponent below order two would be $-2$, excluded by the initial frame bounds. This follows from the two roots $\pm n_i$ of the limiting oscillator equation. For the index-one case $v_*=0$ excludes $-1$ in the normal component, and $+1$ is the first possible exponent on $e_+$. In both cases the unit square then forces the two indicated null exponents.

Put $I_A=\mu_A P_0,\ I_B=\mu_B Q_0$. The angular momentum of each binary in these coordinates has bounded $e_-$ component and vanishing $e_+$ component. The limiting axial component is $\pm i\sigma n_i I_i$ with the same sign for both, as $e_-\times e_+$ is a common signed imaginary multiple of $n$. The center angular momentum vanishes. Thus
$$
             |\mathbf L|^2=-\sigma^2(n_A I_A+n_B I_B)^2,
       \quad U=-\sigma^2(n_A^2 I_A+n_B^2 I_B).                    \tag{6}
$$
This proves the angular formula without assuming that the orbit is planar or that the leading orthogonal-frame velocity has a fixed axis at every order.

Define $\kappa_{ij}=m_i m_j/(m_i+m_j)^{1/3}$ with the positive real cube root. Setting $t=I_B/I_A$, (6) gives the finite list
$$
    t^3=\frac{n_A^4\kappa_B^3}{n_B^4\kappa_A^3},\qquad
    \mathcal J=\frac{\kappa_A^3}{n_A^4}
             (n_A^2+n_B^2 t)(n_A+n_B t)^2 .                       \tag{7}
$$
All three phases of $t$ can be retained for the following argument.

## Global consequence for generic masses

Assume now the three independent mass ratios are algebraically independent over the rationals, and every pole has four maximal lengths. The sets (7), allowing both orders of the pairs, are disjoint for different partitions. To see this algebraically, take the product of differences over all cube-root choices for two candidate partitions. This is rational in the masses. It is not identically zero. Let one mass approach zero with the three others generic positive numbers. In every phase the formula (7) tends to $\kappa_{ij}^3$ for the surviving pair of the partition, using the constant and the cubic coefficients of its numerator. Two different partitions have different surviving pairs. Thus the rational product of differences is nonzero generically and, by homogeneity, at algebraically independent mass ratios.

All poles must therefore have the same bounded partition. On the normalization of the projective curve the two physical binary lengths have no poles and are constant. The case $(2,1)$ above is then impossible since $Q_1\ne0$. In the other case (4) requires $C_A=C_B=0$. Let $t=Y/X$ and consider the function with its prescribed local signed roots
$$
                  F(t)=\sum_{i,j} m_i m_j(\alpha_i+\beta_j t)^{-1/2}.
$$
Both $F$ and its derivative vanish at the indicated nonzero $t$, by the definitions of $C,C_B$. The product over the eight choices of relative signs of the four terms, multiplied by $\prod_{ij}(\alpha_i+\beta_j t)^4$, is a polynomial of degree at most twelve with rational mass coefficients. It would have a multiple root there. At $(m_1,m_2,m_3,m_4)=(2,3,5,7)$ the polynomial has degree twelve and is squarefree, as verified in [check_cycles.py](check_cycles.py). The discriminant is therefore nonzero at algebraically independent mass ratios. This contradiction proves the proposition.

Combined with the exclusions of the other pole graphs, the argument rules out nonconstant distance curves for algebraically independent mass ratios. It does not rule out two-dimensional distance closures.
