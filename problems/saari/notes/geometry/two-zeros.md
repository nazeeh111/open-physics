# Two vanishing homogeneous lengths at infinity

This continues [the projective argument](infinity.md), using the original notation of [the dimension bound](adjacent-boundary.md). Assume $n=4$ and distance dimension three. Every component at infinity is a full quadric surface with exactly two zero homogeneous lengths at its generic point. We will exclude the adjacent case and show that in the disjoint case both corresponding physical lengths are bounded there. We work over complex numbers throughout. A bounded physical length here means a function without a pole along a divisor, including the possibility of a zero.

## The reduced phase field and the time scale

At a generic point on any of these quadrics, the limiting normalized configuration has full rank. For adjacent zeros, the two relative vectors are nonorthogonal null vectors. The displacement of body 4 from the 123 center has a fixed nonzero square proportional to their pairing by the zero inertia condition, and can be taken normal to their plane. For disjoint zeros, the two binary vectors and their center displacement are three null vectors with independent pairings. The determinant of their Gram matrix is twice the product of the three pairings. In both cases the square data are realizable by complex Gram factorization. The full rank condition holds on a nonempty Zariski open set. We therefore have full rank also at a generic point of the orbit.

Use an invertible matrix $X$ of three independent relative position vectors and the corresponding matrix $\dot X$. The field
$$
       K=\mathbb C(r_e,\ X^\mathsf T\dot X)
$$
of reduced phase germs is a finite extension of the length field. Here is an explicit justification adapting [Mitra and Cao's velocity argument](https://github.com/am610/SAARI/blob/21839197f0655d19de8b1946da9b9667c884da37/manuscript/main.tex#L1321-L1391). At a fixed real full-rank configuration with positive roots, all velocities in the algebraic fiber must satisfy the vanishing of every positive derivative of $U$. These derivatives are rational expressions with fixed nonzero denominators at the configuration. In the reduced coordinates, $\dot X$ is recovered linearly at that fixed $X$. If the fiber had positive dimension, it would contain velocities escaping to infinity. Divide by their Euclidean norms and pass to a unit limit $V$ over $\mathbb C$. The top homogeneous term in the $j$th derivative of $U$ is the $j$th derivative along the affine line in direction $V$. This follows inductively since velocity advection raises velocity degree by one and force differentiation lowers it by one. Thus $U$ is constant along the complex affine line. Continuing the reciprocal square roots along a ray to infinity avoiding their finitely many zeros, every varying term tends to zero. Its value at zero had positive weight and positive root. Consequently no length varies. The centered velocity vectors then span a totally isotropic space by polarization, and the linear terms of squared lengths force any common nonzero null direction to be orthogonal to the full position span. This is impossible. Hence the fiber is finite at each such real point. The real full-rank arc is dense in the algebraic closure, proving generic finiteness and the finite field extension.

The physical time derivation $\delta$ preserves $K$. For example, with $G=X^\mathsf T X$ determined by squared lengths and $J=X^\mathsf T\dot X$, one has $\dot X^\mathsf T\dot X=J^\mathsf T G^{-1}J$. All accelerations are rational linear combinations of the relative vectors.

Fix any prime divisor above a chosen infinity quadric in the normalization of the length variety in this field. Use the scale $z=1/r_{e_0}$ for a remaining edge $e_0$ of nonzero homogeneous length. Write $\nu$ for the order normalized by $\nu(z)=1$. The residue field is finite over the rational functions on the quadric. Choose two ratios $y_1,y_2$ of remaining lengths giving a transcendence basis on it. After a finite extension we can use a frame $X^\circ$ with the same Gram matrix as $X$ for which $zX^\circ$ has bounded entries and invertible reduction. This uses Gram factorization of $z^2G$ with a fixed nonsingular choice of pivots. Put $V^\circ=(X^\circ)^{-\mathsf T}J$ and
$$
       \Omega=(V^\circ-\delta X^\circ)(X^\circ)^{-1}.
$$
Differentiation of the Gram identity makes $\Omega$ skew. The operator $\nabla=\delta+\Omega$ on vectors satisfies $\nabla X^\circ=V^\circ$ and $\nabla V^\circ$ is the Newton acceleration. The latter follows by differentiating $J$ and using invertibility. The skew term just allows the frame to move while computing inertial derivatives.

Take $h=z^\gamma$ where
$$
 \gamma=\max\left(0,-\nu(\delta z/z),-\nu(\delta y_1),
                   -\nu(\delta y_2),\max_{i,j}-\nu(\Omega_{ij})\right).
$$
All real powers used here and below are rational. Work in the completed valuation field, after taking any necessary finite roots. The operator $h\delta$ preserves the valuation ring and its maximal ideal. One proof uses expansions in a uniformizer $\pi$ with $z=\pi^e$ for a positive integer $e$, adjoining a root of a unit if necessary. Use a coefficient field lifting the residue field over $\mathbb C(y_1,y_2)$. Such a lift is obtained by lifting the simple root of a primitive element's minimal polynomial in the complete valuation ring. The derivatives of lifted coefficients under $h\delta$ are bounded, by implicit differentiation and separability. Also $h\delta\pi/\pi$ is bounded. Thus the termwise derivation on Laurent series preserves order in the sense of not decreasing it. It agrees with the original scaled derivation on our function field by uniqueness of the extension from $z,y_1,y_2$ to a separable algebraic extension. The same assertions apply to $h\nabla$ on vectors.

For Taylor differentiation in the rescaled physical time $t=h\tau$, the factor $h$ is held fixed at the initial point. Each $h^j\delta^j$ still preserves orders, by
$$
 h^{j+1}\delta^{j+1}
      =h\delta\circ(h^j\delta^j)-j(\delta h)(h^j\delta^j),
$$
since $\delta h=\gamma h\delta z/z$ is bounded. The vector formula is identical. Thus every time derivative of a quantity rescaled by its own initial order is bounded. We may compare Puiseux coefficients as formal series in $\tau$, and all normalized leading physical lengths are units at $\tau=0$.

Two additional consequences will be used.

1. If $h\to0$, at least one leading velocity of $zX^\circ$ in scaled time is nonzero. Otherwise differentiation of the normalized lengths at the initial time gives strictly positive order for $h\delta z/z$ and $h\delta y_i$. The induced derivation on the residue field vanishes because it vanishes on the transcendence basis. It follows that $h\delta(zX^\circ)$ has zero reduction. Using the assumed vanishing of $zh\nabla X^\circ$ and the invertible reduction of $zX^\circ$ shows $h\Omega$ also reduces to zero. This contradicts the definition of $\gamma$.
2. When the leading normalized positions follow affine lines, every leading bounded physical length is algebraic as a function of $\tau$ over the field of residue constants. Indeed a residue polynomial relation over the two ratios lifts to a relation of positive valuation. Every rescaled derivative preserves this positive valuation, so the same relation holds for the leading series in $\tau$. Its coefficients are algebraic over the rational functions of $\tau$ by the affine lines, and a coefficient nonzero at the initial point remains a nonzero germ.

For coefficient calculations using analytic continuation, one can work over complex constants. Each finite comparison uses only finitely many initial Puiseux coefficients, the masses, the conserved scalars and any fixed radicals. Their field over the rationals embeds in $\mathbb C$. All conditions used in those comparisons, including the generic nonvanishing conditions, are preserved. Positivity of the original masses is used only to ensure specified real constants are nonzero or unequal and these constants may be fixed by the embedding.

## Remaining lengths and affine lines

Write $F=\sum_{e\ {\rm remaining}} w_e/l_e$ with $l_e=z r_e$. The two distinguished binary lengths are omitted. At the generic point of the quadric every nonempty remaining reciprocal subsum is nonzero. Indeed one can take any specified remaining edge to zero alone on the quadric with the other three nonzero. The analogous weighted squared subsums are nonzero except for the full sum, by linear independence modulo the inertia hyperplane.

When the leading normalized positions follow affine lines, the four remaining squares are polynomials of degree at most two in $\tau$. If $F_0$ is entire then it is constant, since each branch is bounded outside a large disk. Passing to infinity as before and using the reciprocal subsum condition forces all four remaining squares constant. The two distinguished normalized squares vanish identically. Thus full rank gives zero leading velocities, contrary to the first consequence above when $h\to0$.

We also use a slightly stronger version. Suppose $F_0$ can be continued holomorphically through every finite point other than one possible point $t_*$ along paths avoiding that point. Then every nonconstant remaining square has zeros only at $t_*$. In fact the terms with a simple zero at an ordinary point would give a sum of half-integer powers, which must vanish identically as a germ for holomorphy. Continuing this sum back to zero would contradict the reciprocal subsum condition. Terms with a double zero give simple poles with constant residues, so cancellation would give the same contradiction. Consequently every varying normalized square is proportional to $L$ or $L^2$ with $L$ affine, $L(0)=1$, $L(t_*)=0$. The inertia identity forces the weighted coefficients of each nonconstant group to vanish, possible only if a single group contains all four. A common affine factor of degree one is impossible. Indeed for a full-rank affine motion the identity $X(\tau)^\mathsf T X(\tau)=p(\tau)X(0)^\mathsf T X(0)$ implies the velocity map on the initial basis has scalar symmetric part and skew part with scalar square. As shown in [the single-zero argument](infinity.md), that skew part is zero in dimension three. Thus $p$ must be the square of an affine polynomial.

## Adjacent distinguished edges

Take them to be $12,13$. Put $u=z(q_2-q_1)$ and $v=z(q_3-q_1)$ in the inertial Taylor frame, $C=u\cdot v$, $K=u'\cdot v-u\cdot v'$, with primes for scaled time. The initial reduction $c=C_0(0)$ is nonzero. Denote the physical lengths by $r,s$, and put
$$
     A_0=w_{12},\quad B_0=w_{13},\quad a=m_1+m_2,\quad b=m_1+m_3,
     \qquad f=r^{-3},\quad g=s^{-3}.
$$
Then
$$
 \begin{split}
 A_0/r+B_0/s&=U-zF,\\
 u''&=h^2(-af u-m_3g v+z^3 R),\\
 v''&=h^2(-m_2 f u-bg v+z^3 S).
 \end{split}                                                     \tag{1}
$$
Here $R,S$ are analytic in the remaining normalized data. The displacement of body 4 from the center of 123 has acceleration of order $h^2z^3$. The exact scalar equations, with $P=r^2,\ Q=s^2$, are
$$
\begin{split}
 \frac{z^2}{h^2}P'''&=-2m_3[g'C+g(2C'+K)]-2az^2(f'P+2fP')+z^3R_1,\\
 \frac{z^2}{h^2}Q'''&=-2m_2[f'C+f(2C'-K)]-2bz^2(g'Q+2gQ')+z^3S_1,\\
 K'&=h^2[(-af+bg)C-m_3g v^2+m_2 f u^2+z^3(R\cdot v-u\cdot S)].
\end{split}                                                       \tag{2}
$$
The remainders $R_1,S_1$ use positions and first derivatives only. When the leading normalized accelerations vanish, write
$$
 u_0=A u_*,\quad v_0=B v_*,\quad C_0=cAB,\quad
 K_0=c(A'B-AB'),
$$
where $A,B$ are affine and equal to one initially. This follows because the lines are null in dimension three.

The potential leaves three alternatives for the distinguished lengths. Both have order zero, one is a unit and the other has a weak pole of order less than one, or both vanish with equal order. We examine each.

### Both lengths are units

First suppose $h=1$ and use leading quantities in the following paragraph. Inertia makes $C$ polynomial of degree at most two by the affine motion of the 123-to-4 displacement and the two null squares. The first two equations of (2) give $(fg C^4)'=0$ and $K=(C/2)(f'/f-g'/g)$. Together with $A_0/r+B_0/s=U$ these show $f,g$ are algebraic. If $C$ is nonconstant, at any branch over infinity one of $f,g$ tends to a nonzero constant and the other tends to zero, by the fixed nonzero sum and vanishing product of the reciprocals. Hence the expression for $K$ gives $K'=O(\tau^{\deg C-2})$ by Puiseux expansion. The last equation of (2) gives instead a nonzero leading term of degree $\deg C$. If $C$ is constant, so are $f,g$ and $K=0$. Now $af=bg$. Both $u',v'$ are orthogonal to the nondegenerate plane of $u,v$. Twice differentiating the null squares and $C$ gives
$$
       (u')^2=m_3g C,\qquad (v')^2=m_2 f C,\qquad u'\cdot v'=af C.
$$
The orthogonal complement is a line, so $ab=m_2m_3$, impossible.

Suppose next $h\to0$, and put $D=z^2/h^2$. The leading positions follow affine lines. For $D\to\infty$, (2) gives quadratic or lower $P_0,Q_0$. Their weighted reciprocal square roots have nonzero constant sum, so both are constant by taking a branch to infinity. For $D\to0$, the first two equations of (2) give
$$
                 g_0\propto A^{-3}B^{-1},\qquad
                 f_0\propto A^{-1} B^{-3}.
$$
The potential again forces $A=B=1$ by taking a branch to infinity, and $P_0,Q_0$ are constant.

For $D=1$, define $p=A_0/U,\ q=B_0/U,\ x=p/r_0$, so $1-x=q/s_0$. By the residue argument $x$ is algebraic in $\tau$. Set $\lambda=m_3/(p^2q^3)=m_2/(p^3q^2)$ and in the next calculation use $C,K$ for $C_0,K_0$. Then
$$
 \begin{split}
 (x^{-2})'''&=-2\lambda[-3(1-x)^2x'C+(1-x)^3(2C'+K)],\\
 ((1-x)^{-2})'''&=-2\lambda[3x^2x'C+x^3(2C'-K)] .
 \end{split}                                                     \tag{3}
$$
If $x$ varies, it takes both values zero and one on its compact algebraic curve. Neither can occur at a finite value of $\tau$. For example, a zero of order $\ell>0$ measured in the local time difference gives a left pole of order $2\ell+3$ in the first equation, whereas the right side has order at least $\min(0,\ell-1)$. At a place over infinity with $x\sim k\tau^{-\ell}$, let $C\sim c_1\tau^j$. If $j=1,2$, let $\sigma=K/c_1=\pm1$ for $j=1$ and $\sigma=0$ for $j=2$ (the lower constant $K$ drops out then). The first equation gives $\ell=(j+2)/2$, since $2j+\sigma\ne0$. The two equations would require
$$
 \lambda c_1 k^2
    =-\frac{j(j+1)(j+2)}{2(2j+\sigma)}
    =\frac{\ell(\ell+1)(\ell+2)}{-3\ell+2j-\sigma}.
$$
The two fractions are respectively $-1,-15/4$ for $(j,\sigma)=(1,1)$, $-3,-35/4$ for $(1,-1)$, and $-3,-12$ for $(2,0)$.

For $j=0$, $K=0$, and the second equation at this same place gives $\ell=1,\ \lambda c_1 k^2=-2$. Integrate the first equation once to get $(x^{-2})''=-2\lambda c_1(1-x)^3+c_2$. At the zero of $x$ at infinity this gives $c_2=\lambda c_1$. At a place where $x$ tends to one, necessarily also over infinity, it gives $c_2=0$. Hence $x$ is constant. Equation (3) then forces $C'=K=0$ and $A=B=1$.

In all three regimes the coefficient of $z$ in the potential forces $F_0$ entire, a contradiction. Here are the recursion details. For $D\to\infty$ the first two equations of (2), divided by $D$, have a strictly positive order factor in every term. Thus every coefficient through order one of $P,Q$ and the positions is polynomial in $\tau$, inductively by integration, since the first terms involving external forces occur above order one. For $D\to0$, use the equations to solve at each successive order for $g_j',f_j'$. Their leading coefficients are nonzero constants since $C_0=c$ and $C_0'=K_0=0$. The position coefficients at that order are polynomial by the factor $h^2$ in (1). The terms with $D$ involve only earlier coefficients. This again gives polynomial coefficients by integration. For $D=1$, the system of third derivatives of $P,Q$ is regular, and its linearization through order one has entire coefficients, since the leading $P,Q$ are constant and positions affine. Each coefficient solves a linear ordinary differential equation with entire coefficients and entire forcing from earlier orders. Thus the germs extend to entire functions. Taking the coefficient of $z$ gives the assertion in every case.

### One unit and one weak pole

After relabeling let $r$ be the unit and $s=z^{-\delta_0}l$ with $0<\delta_0<1$. Write $r_*=A_0/U$, $Q=l^2$, $G=l^{-3}$ and
$$
 J=\frac{r^2-r_*^2}{z^{\delta_0}},\quad
 r=\frac{r_*}{1-(B_0 z^{\delta_0}/l+zF)/U},\quad
 D=z^{2-2\delta_0}/h^2,\quad \eta=1-\delta_0.
$$
If $h=1$, the leading $u$ is a nonconstant harmonic scalar multiple of $u_*$. Since $v''=-m_2 r_*^{-3}u$ at leading order, $v$ is an affine vector plus $(m_2/a)u$. The identity $v^2=0$ separates the polynomial and harmonic terms and forces $u\cdot v=0$, impossible.

Let $h\to0$. Dividing the first equation of (2) by $z^{3\delta_0}$ and substituting in the second gives
$$
 \begin{split}
 D J'''&=-2m_3[G'C+G(2C'+K)]-a z^{2\eta} f J'+O(z^{3\eta}),\\
 D Q'''&=-2m_2[f'C+f(2C'-K)]+O(z^{2+\delta_0}).
 \end{split}                                                     \tag{4}
$$
Here $f=r^{-3}$. In particular
$$
 J_0=2r_*^2 B_0/(U l_0),\qquad f_0=r_*^{-3}.
$$
For $D\to\infty$, $J_0,Q_0$ are polynomials of degree at most two, hence constant. For $D\to0$, the second equation gives $A'B+3AB'=0$, which forces both affine functions constant. The first then gives $G_0$ constant.
For $D=1$ put $\mu=m_2/r_*^3$. With $C,K$ denoting their leading values, equations (4) reduce to
$$
 Q_0'''=-2\mu(2C'-K),\qquad
 (Q_0^{-1/2})''' Q_0^{3/2}
         =\mu[(3/2)(Q_0'/Q_0)C-(2C'+K)] .
$$
If $C\sim c_1\tau^j$ for $j=1,2$, then $Q_0$ is a polynomial of degree $j+2$ with leading coefficient $q_1$. Set $\sigma=K/c_1=\pm1$ for $j=1$, and $\sigma=0$ for $j=2$. With $\lambda_1=(j+2)/2$, comparison at infinity gives
$$
 \frac{\mu c_1}{q_1}
 =-\frac{j(j+1)(j+2)}{2(2j-\sigma)}
 =\frac{\lambda_1(\lambda_1+1)(\lambda_1+2)}{-3\lambda_1+2j+\sigma}.
$$
These are precisely the incompatible fractions found after (3), with the sign of $\sigma$ reversed. Thus $C$ is constant and $A=B=1,\ K=0$. Now $Q_0$ has degree at most two. At a simple root of $Q_0$, the second equation has pole order two on the left and at most one on the right. Thus $Q_0$ is constant or $Q_0=q_1(\tau-t_*)^2$. The double root with $q_1=-\mu C/2$ actually satisfies both leading equations and must be retained.

It remains to extract the first occurrence of $F_0$. Put $d=\nu(D)=2\eta-2\gamma<2\eta$. When $d\le0$, use the second equation of (4) divided by $D$ to determine $Q_j'''$ through order $\eta$. The position coefficients at that order are affine since $h^2$ has order at least $2\eta$, and $f$ depends on $Q$ only after a positive shift $\delta_0$ and on $F$ at order one. Thus induction gives polynomial $Q_j$ for constant $Q_0$, or analytic continuation along every path avoiding $t_*$ for the double root. The first equation gives the same property of $J_j$ through order $\eta$. But $J_\eta$ contains $2r_*^2 F_0/U$ plus terms with that same property. Hence $F_0$ is entire or continues away from just $t_*$. In the latter case $s_{23,0}=-2C$ is constant. The stronger affine-line observation then excludes every varying group, forcing zero leading velocities contrary to $h\to0$.

For $d>0$ put $j_1=d+\eta,\ j_2=\min(1,2d+\eta)$. Through order $j_2$ the positions have polynomial coefficients. Through orders strictly below $j_1$ and at most $j_2$, so does $Q$. The following details justify this joint induction. In the first equation of (4) solve for the derivative of each coefficient of $G=Q^{-3/2}$ using $C_0=c$, $C_0'=K_0=0$. The first direct dependence of $D J'''$ on $F_0$ is at $j_1$. The term $z^{2\eta} fJ'$ and the exterior error cannot contribute any nonpolynomial term before $3\eta>j_1$. For the positions, a possible first nonpolynomial $Q_{j_1}$ could first enter (1) through $f$ at $j_1+\delta_0=1+d$, or through $z^{3\delta_0}G$ at $j_1+3\delta_0>1$, both above $j_2$. The direct $F_0$ contribution to the positions is above one because $h^2$ has positive order.

When $j_1\le j_2$, the first equation of (4) at $j_1$ gives $Q_{j_1}$ equal to a nonzero constant multiple of $F_0''$ modulo polynomials. This uses the nonzero derivative of $Q^{-3/2}$ at the constant $Q_0$ and the nonzero coefficient $2r_*^2/U$ in $J_\eta$. At order $j_2$ in the second equation, the first possible nonpolynomial term on the left is a nonzero constant times $F_0^{(5)}$ precisely if $2d+\eta\le1$. The first such term on the right is a nonzero constant times $F_0'$ precisely if $2d+\eta\ge1$, from the direct $-3 r_*^{-3} F_0/U$ contribution to $f_1$. At equality both occur. Thus $F_0$ satisfies a nontrivial constant-coefficient linear differential equation with polynomial forcing, which makes it entire. This is the required contradiction.

### Both physical lengths vanish

Put $\ell=z^p$ with $p>0$ their common order, $\rho=m_3/m_2,\ \kappa=m_2/\rho^2$. Define
$$
 P=r^2/\ell^2,\quad Q=s^2/(\rho^2\ell^2),\quad
 W=(U-zF)/A_0,\quad f=P^{-3/2},\quad
 g=f(1-\ell W\sqrt P)^3.
$$
Take $\sqrt P=r/\ell$. Then $s=-\rho r/(1-\ell W\sqrt P)$ and $Q=P/(1-\ell W\sqrt P)^2$. Set
$$
 H=h^2/\ell^3,\qquad D=(z\ell)^2/H,\qquad E=\ell D,\qquad Z=(Q-P)/\ell .
$$
The factor $H$ must be bounded because $u'',v''$ are bounded and the leading $u,v$ are independent at the initial point. The equations are those of the [finite adjacent obstruction](adjacent-boundary.md), with $b$ there replaced by $(m_1+m_3)/\rho^3$. For clarity the equations needed here are
$$
 \begin{split}
 -E Z'''&=2\kappa[(g+f)'C+2(g+f)C'+(g-f)K]+O((z\ell)^2),\\
 D(2P+\ell Z)'''&=2\kappa[(g-f)'C+2(g-f)C'+(g+f)K]+O((z\ell)^2),\\
 K'&=H[-(af+(b/\rho^3)g)C+O((z\ell)^2)],\\
 D P'''&=2\kappa[g'C+g(2C'+K)]+O((z\ell)^2).
 \end{split}                                                     \tag{5}
$$
The error terms of order $(z\ell)^2$ come from the individual binary terms and use only $P,Q$ and their first derivatives. The exterior force terms have order $(z\ell)^3$. The positions satisfy equations with factor $H$ and analytic dependence on $P$ and the positions as before. We have
$$
       Z=2WP^{3/2}+O(\ell),\qquad g-f=-3\ell W/P+O(\ell^2).
$$
Unlike a finite boundary, $W_0=U/A_0$ is constant and nonzero. Its first exterior correction at order one is $V=-F_0/A_0$.

If $H=1$, the second equation forces $K_0=0$ while the third gives a nonzero initial derivative. Hence $H\to0$ and the leading positions are affine.

Suppose first $E=1$ or $E\to\infty$. Here $D\to\infty$, so $P_0$ is polynomial of degree at most two. If $E\to\infty$, then $Z_0'''=0$, forcing $P_0$ constant. If $E=1$, the first equation gives, with $P_0$ denoted by $P_*$ in this display,
$$
 -\frac38 W_0 P_* P_*'(6P_* P_*''-(P_*')^2)
       =2\kappa\left[-\frac32 P_*' C_0+2P_* C_0'\right].
$$
For quadratic $P_*$ the left side has degree five and the right side at most three. For nonconstant linear $P_*$ the equation first forces $C_0$ divisible by $P_*$. Substituting $C_0=P_* L$ makes $P_*'L+4P_*L'$ constant, so $L$ is constant.

In these regimes the first occurrence of $F_0$ forces its analytic continuation across every finite point off the zeros of $P_0$. Indeed the equation for $P'''$ in (5) has a factor $D^{-1}$ of positive order, and the position equations have the positive order factor $H$. Neither contains $F_0$ through order one, since the first exterior correction in $g$ occurs at $1+p$ and the external forces have order at least $3+3p$. Thus all coefficients of $P$ and positions through order one are obtained by integration of functions holomorphic away from those zeros, beginning with affine positions and polynomial $P_0$. The right side of the first equation divided by $E$ is then also holomorphic there through order one. The coefficient of order one in $Z$ contains $2 V P_0^{3/2}$ plus such holomorphic functions. Integrating its third derivative proves the asserted continuation. For constant $P_0$ this makes $F_0$ entire. For linear $P_0$ the remaining square $s_{23,0}=-2 C_0$ is proportional to the same nonconstant linear polynomial. The stronger affine-line observation above rules this out as well.

Now take $E\to0$. The first equation gives
$$
             P_0=P_0(0)(AB)^{4/3}.
$$
If $D\to\infty$, then $P_0'''=0$. If $D=1$, then $P_0'''=2\kappa f_0 K_0$ is rational. As in the finite adjacent obstruction, the normalized trace argument forces $P_0$ constant in both cases. If $D\to0$, then $K_0=0$ and $A=B=L$ is affine. To see that $L$ is constant, put $d=\nu(D)$ and $e=\nu(H)$ and compare the first possibly nonzero coefficient of $K$ at order $j=\min(d,e,p)$. Equation (5) gives $K=O(z^j)$. For nonconstant $L$, the second equation gives at this order a nonzero multiple of $L^{11/3}$ when $d=j$, plus a nonzero multiple of $L^{7/3}$ when $p=j$. These terms arise respectively from $P_0'''/(2\kappa f_0)$ and $-[(g-f)'C+2(g-f)C']/(2f_0)$ using the coefficient of $\ell$ in the latter. The term $D\ell Z'''$ has order greater than $j$. The third equation makes the derivative of this coefficient zero or a constant times $L^{-2}$, so the coefficient must be rational. Distinct cube-root classes prevent either displayed nonzero term. If only $e=j$, the coefficient is zero but its derivative is nonzero. Hence $L$ is constant in every case.

We now have $P_0=P_0(0)=p_0\ne0,\ A=B=1,\ C_0=c,\ K_0=0$. Set
$$
       j_*=\min(1+p,1+p+d)>0,\qquad d=\nu(D).
$$
As in the finite obstruction the first equation of (5) shows inductively that $P_j$ is polynomial for $j<j_*$, and position coefficients are polynomial through $j_*$. In detail the position equations have positive order factor $H$. The first direct exterior contribution to $g-f$ is at $1+p$ and to $E Z'''$ at $1+p+d$. Until then the only dependence on the new coefficient $P_j$ in the first equation is $-6\kappa c\,p_0^{-5/2}P_j'$. The terms of order $(z\ell)^2$ are above $j_*$. At $j_*$ the equation therefore gives, modulo polynomials,
$$
 P_{j_*}\equiv
 \mathbf 1_{1+p+d=j_*}\frac{p_0^4 V''}{3\kappa c}
       -\mathbf 1_{1+p=j_*}p_0^{3/2}V.                           \tag{6}
$$
All powers of $p_0$ use the chosen $\sqrt P$ branch.

For $d>0$ use the second equation at $1+p$. Its left side is polynomial, and its right side, modulo polynomials, is $-6\kappa c V'/p_0$. For $d<0$ use order $d+j_*$. The left side is $2P_{j_*}'''$ modulo polynomials while the right side is polynomial. Equation (6) makes $V^{(5)}$ polynomial. For $d=0$ compare at $1+p$ and substitute (6). The two terms involving $V'''$ on the left cancel and one gets
$$
             \frac{2p_0^4}{3\kappa c}V^{(5)}
                    +\frac{6\kappa c}{p_0} V'\equiv0
                  \pmod{\mathbb C[\tau]} .
$$
Thus $F_0$ is entire in each case, again a contradiction. This rules out all adjacent two-zero quadrics.

## Disjoint distinguished edges

Write the distinguished edges as $12,34$. We need only exclude a weak pole of one of their physical lengths, since the next global step uses boundedness. If one has a pole the other is necessarily a unit, by the fixed nonzero potential. Use $u=z(q_2-q_1)$, $v=z(q_4-q_3)$ and $w$ equal to the normalized displacement of the center of 34 from the center of 12. Use the notation of the one-unit case above, now with $r=r_{12}$, $s=r_{34}=z^{-\delta_0}l$, $A_0=w_{12}$, $B_0=w_{34}$, $a=m_1+m_2$ and $b=m_3+m_4$. Put $\eta=1-\delta_0$ and $Q=l^2$, $J=(r^2-r_*^2)/z^{\delta_0}$.

For disjoint pairs the internal force in each relative equation uses only its own binary vector. With $R,S$ the normalized exterior forces, the scalar third derivative identities become
$$
 \begin{split}
 J'''&=-2a h^2\frac{B_0}{A_0}(1/l)'
          +h^2 z^\eta(2u\cdot R'+6u'\cdot R-2a F'/A_0),\\
 Q'''&=2b h^2 z^{3\delta_0}(1/l)'
           + h^2 z^{1+2\delta_0}(2v\cdot S'+6v'\cdot S).
 \end{split}                                                     \tag{7}
$$
The leading $Q_0$ is polynomial of degree at most two. As $J_0=2r_*^2B_0/(U l_0)$, the first equation says $(1/l_0)'''$ is a constant times $(1/l_0)'$. Hence $1/l_0$ is entire, so $Q_0$ must be constant. The second equation also implies every $Q_j$ through order $\eta$ is polynomial by induction.

If $h\to0$, all leading positions are affine. The first equation gives polynomial $J_\eta$. As before $J_\eta$ contains $2r_*^2 F_0/U$ plus polynomial terms, impossible. If $h=1$, $u_0$ is harmonic of squared frequency $\omega^2=a/r_*^3$ while $v_0,w_0$ are affine. The coefficient at $\eta$ in the first equation gives
$$
         \frac{2r_*^3}{A_0}(F_0'''+\omega^2F_0')
               =2u_0\cdot R_0'+6u_0'\cdot R_0+
                      \text{a polynomial in }\tau.
$$
This is precisely the pole comparison of [the bounded-velocity single-zero case](infinity.md), with no 34 term in $F_0$. For clarity, the same open conditions hold here. The vectors $W_{3,*},W_{4,*}$ there are $w_*+\epsilon_j v_*$ for two distinct nonzero real constants $\epsilon_j$. The three pairings of $u_*,v_*,w_*$ are independent up to scale at the generic point of the quadric. Therefore
$$
 a_j=2\epsilon_j w_*\cdot v_*,
 \qquad b_j=2u_*\cdot w_*+2\epsilon_j u_*\cdot v_*
$$
are nonzero and the ratio $(a_3/b_3)/(a_4/b_4)$ is not any prescribed constant. All four targets are distinct. At a zero of a crossing square the extra polynomial has no pole, so the simple-zero order mismatch and the double-zero factor-two mismatch apply without change. This proves boundedness of both physical lengths on every divisor over a disjoint-pair infinity surface.

## Conclusion

Two different disjoint edge pairs on four bodies have no common edge. The corresponding two-zero quadric surfaces in the infinity hyperplane intersect in only finitely many points, since four zero lengths leave two coordinates subject to a single nontrivial quadratic equation in a projective line. There can be only one of these surfaces in the infinity section. Indeed intersect the irreducible projective threefold with a general hyperplane avoiding all those finitely many intersection points. The resulting projective surface is irreducible by Bertini irreducibility. Its hyperplane section at infinity must be connected, since a nonempty effective ample divisor on a projective irreducible surface has connected support. One proof of this last fact pulls back to a smooth resolution of the normalization. The hyperplane pullback is nef with positive square. If its support were divided into disjoint nonempty parts, each would have positive square by the projection formula, because each includes a curve mapping onto a curve. Two orthogonal positive-square divisors contradict the Hodge index theorem.

Thus there is a fixed disjoint pair of indices whose physical lengths have no pole along any divisor above infinity in the normal projective model. There are no poles in the ordinary affine chart either. A rational function on a normal variety regular in codimension one is regular, and regular functions on a projective irreducible variety are constant. Both lengths are therefore constant. The four remaining lengths satisfy a fixed weighted square sum and fixed weighted reciprocal sum. Their dimension is at most two, since the quadric of a fixed positive weighted square sum is irreducible and the reciprocal sum is nonconstant on it by a single-edge pole. This contradicts dimension three.

Combined with the preceding two arguments this would bound the distance dimension of any spatial four-body constant-inertia solution by two. The argument is a mathematical proof draft. Its use of analytic and algebraic geometry and the full order recursions have not been formalized in a proof assistant.
