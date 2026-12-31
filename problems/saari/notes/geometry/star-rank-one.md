# A rank-one force with a nonsingular inner Gram matrix

**Proposed local theorem.** In the spatial four-body distance-curve setting of [the star reduction](star-reduction.md), at a pole with the three maximal lengths $14,24,34$ the following simultaneous conditions are impossible for any positive masses.

* The three inner signed lengths have finite nonzero limits.
* The force matrix of the inner triple has rank one at the limit.
* The Gram matrix of the inner triple has rank two at the limit.

The proof uses only the unit-case frame and projection in that reduction. In particular it does not use its generic-mass polynomial tests. The large finite calculation is explained in [the mass separation note](rank-separation.md). Another small calculation with two equal signed lengths is given below. All scalar products in the complex field are bilinear.

## Form of the two inner modes

Use an orthonormal basis of the inner centered mass plane. The force and Gram have limiting matrices $\operatorname{diag}(\lambda,0)$ and $\operatorname{diag}(P,Q)$ respectively. Here $\lambda=-4s^2$ is on the leading inner line by the star reduction, with $s=(z'/z)_0\ne0$ for the reciprocal pole scale $z$. Also $\lambda P=U>0$. The [angular projection](equal-star.md) for a zero second eigenvalue gives $U|\mathbf L|^2=U^3/\lambda$. The calculation uses only orthogonality and the unit-case bounds. In particular $\lambda>0$ and $P>0$. Change units to set $P=\lambda=1$. Explicitly multiply positions by $a=(\lambda/P)^{1/5}$, masses by $b=a^3/\lambda$ and time by $\sqrt\lambda$. Gravity is unchanged. The new eigenvalue is $b\lambda/a^3=1$ and the new mass-orthonormal modal square is $a^2 bP=a^5P/\lambda=1$. Put $r=Q/P\ne0$.

Call the two inner columns $u,v$, so the inner positions relative to their center are $p_i u+q_i v$ for mass-orthonormal centered scalar labels $p,q$. The exterior body relative to this center is $w$. All $p_i\ne0$ since the three exterior edges are maximal. Write $\ell_i$ for the signed length at the limit on the inner edge opposite $i$. Use cyclic differences $\alpha_i=p_j-p_k,\ \beta_i=q_j-q_k$. Then
$$
 \ell_i^2=\alpha_i^2+r\beta_i^2,\qquad
              \ell_i^{-3}=-p_j p_k .
$$
The second identity follows from the off-diagonal entries of the rank-one mass Laplacian. Thus $p_i$ is a common multiple of $\ell_i^3$. The zero-force equation on $q$ gives $m_jm_k\beta_i/\ell_i^3$ independent of $i$. This common value is nonzero because $q$ is nonconstant.

Define $t_i=\alpha_i/\beta_i,\ \omega_i=m_jm_k\beta_i^2/\ell_i^3$. The slopes $t_i$ are distinct since two edge forms are always independent. Write $\langle f\rangle=\sum\omega_i f(t_i)$, and let $a,b,c$ be the elementary symmetric functions of the three slopes, so their monic cubic is $t^3-at^2+bt-c$. The force limit gives
$$
          \langle1\rangle=\langle t\rangle=0,\qquad \langle t^2\rangle=1 .
$$
In particular to evaluate the bracket on a polynomial, reduce it modulo this cubic and take the quadratic coefficient. Put
$$
 \begin{aligned}
 A&=ra-c,\quad J=b-r,\quad H=A^2+rJ^2,\\
 d&=\left\langle t/(t^2+r)\right\rangle=-A/H,\qquad
 k=\left\langle t^2/(t^2+r)\right\rangle=-rJ/H .
 \end{aligned}                                                       \tag{1}
$$
Indeed $H=\prod_i(t_i^2+r)\ne0$ and the two identities follow by polynomial division. They imply $\langle1/(t^2+r)\rangle=-k/r$ and $\langle t^3/(t^2+r)\rangle=-rd$.

## Newton's equations in a null basis

Take the formal inertial coordinates and exact time parameter $s z\partial_z$ as in [the cycle argument](cycles.md), using the same resonance exclusion from $w'=O(z^2)$ in the original moving frame. Write $D=z\partial_z$ and use the square $xy+h^2$ for minus, plus and normal components. The two columns have the form
$$
 u=(z^{-2}l,z^2 m,\sqrt r\,n),\qquad v=(z^{-2}B,z^2 C,\sqrt r\,K),
 \qquad (l,m,n,B,C,K)_0=(1,1,0,0,0,1).                          \tag{2}
$$
Here $m$ without an index is a component series. For the justification, minus components have order at least $-2$ and the second vanishes at that leading order. The plus components initially have nonnegative orders and the normal components have order at least $-1$. On either of the last two coordinates, a nonzero leading term below force order must be at an indicial root $0,\pm2$, since the limiting matrix is diagonal. Thus normals are bounded, with zero constant on $u$. The $v$ plus component cannot have a nonzero constant by the bounded mixed product. The $u$ plus component has zero constant by its equation. No plus component can have a first positive order below two. The limiting Gram entries now give (2) after a null rescaling. Choose the sign of $\sqrt r$ accordingly. The outer plus component can be normalized to $1+O(z^3)$ by the parameter scaling. The bounded outer normal has zero constant after a constant null rotation fixing the minus line. The minus component is bounded and has derivative $O(z)$. These orders follow also from the outer equation with force of orders at least $1,3,2$ in the respective components, as in the cycle argument.

Write $P_u=u^2,\ P_v=v^2,\ R=u\cdot v$. The exact inner force matrix has entries $1+f,g,h$ in positions $11,12,22$ respectively. Thus
$$
 \begin{aligned}
 D_t&=\frac{t^2 P_u+2t R+P_v}{t^2+r},\\
 (1+f,g,h)&=\left\langle(t^2,t,1)D_t^{-3/2}\right\rangle,\qquad
 U_{\rm in}=\left\langle(t^2+r)D_t^{-1/2}\right\rangle .
 \end{aligned}                                                     \tag{3}
$$
The bases of the fractional powers have constant term one. Let $\gamma_i$ be the leading signed coefficient of $1/r_{i4}$ at order one, $\gamma_i^2=-1/p_i$. Set $d_i=q_i/p_i$, $s_i=m_4m_i\gamma_i$ and
$$
 S=\sum s_i,\quad T=\sum s_i d_i,\quad \Phi=\sum m_i m_4/r_{i4}.
$$
Through order two the equations on a pair of component series $(L,V)$ are
$$
 (D+j)^2\binom{L}{V}
       =4\begin{pmatrix}1+f&g\\g&h\end{pmatrix}\binom{L}{V}
          +4F,\qquad
 (L,V,j)=(l,B,-2),(m,C,2),(n,K,0).                            \tag{4}
$$
Only the plus pair has a nonzero forcing at these orders. Its force and the exterior potential are
$$
 F=z\sum s_i(1,d_i)^\mathsf T(l+d_i B)^{-3/2}+O(z^3),\qquad
     \Phi=z\sum s_i(l+d_i B)^{-1/2}+O(z^3).
$$
Indeed the leading contribution to $r_{i4}^2$ is $-z^{-2}p_i(l+d_i B)$ up to bounded terms. In the normal equation the forcing is $O(z^3)$ since the normal components are bounded.

Finally for $0<j\le2$ the constant inertia and potential give
$$
           [P_u+P_v]_j=-4\Phi_j/j^2,\qquad [U_{\rm in}]_j=-\Phi_j .   \tag{5}
$$
Here brackets or subscripts extract a coefficient. In fact the center equation gives $\mu (w^2)''=-\Phi+O(z^3)$, using bounded inner and center squares and $(w')^2=O(z^4)$. The time multiplier is $s^2=-1/4$.

## Earlier fractional corrections

At a first coefficient of positive order $j<1$, (5) requires $[P_u]_j=[P_v]_j=0$. Then $[h]_j=0$ by (4) on $K$, whereas (3) gives $[h]_j=-3d R_j$. A nonzero correction must have $R_j\ne0$ since the remaining indicial roots of the constant diagonal force after shifting are integers. Therefore $d=0$. Put $z_0=j^2$. The mixed terms from (4) give
$$
 g_j=-3kR_j,\quad B_j=4g_j/(j-2)^2,\quad C_j=4g_j/(j+2)^2,\quad
 n_j=4g_j/(z_0-4).
$$
Using $R_j=(B_j+C_j)/2+r n_j$ yields
$$
             (z_0-4)^2+12k\big((1+r)z_0+4(1-r)\big)=0.        \tag{6}
$$

If $j<1/2$ normalize $R_j=1$ by a parameter change in the coefficient comparison. Then $[P_u]_{2j}=3k$ and $[P_v]_{2j}=-3k$ by expanding (3) in (5). Intermediate powers do not contribute nonlinearly at $2j$. The $K$ equation gives
$$
 h_{2j}=\frac{z_0}{2r}\left(-3k-\frac{144k^2}{(z_0-4)^2}\right)
                        -\frac{36k^2}{z_0-4}.
$$
On the other hand $t/(t^2+r)=k(t-a)$ at the three slopes when $d=0$, by the cubic and (1). Hence the quadratic term in (3) uses $\langle t^2/(t^2+r)^2\rangle=k^2$. This gives $h_{2j}=(3-9/(2r))k^2$. Eliminating $k$ with (6) requires
$$
    (10z_0^2-56z_0+64)r+15z_0^2-24z_0+48=0 .                  \tag{7}
$$

## Coefficients at orders one and two

When $d=0$ and no correction occurs at or below $1/2$, orders strictly between $1/2$ and one cannot enter the order-one products. For $d\ne0$ no fractional power can enter before order two. Indeed the first fractional coefficient would solve the homogeneous equations just used since lower powers are integral. For $1<j<2$ the denominators in that argument are still nonzero.

At order one, assuming no correction at or below $1/2$, (4)–(5) imply
$$
 [P_u]_1=2S,\quad [P_v]_1=-6S,\quad
 f_1=-9S/4,\quad h_1=-3S/(4r),\quad l_1=3S,\quad m_1=-S .
$$
The notation $m_1$ on this line means the first coefficient of $m(z)$. For $V=4g_1,\ w_1=R_1$ we get
$$
 \begin{aligned}
 B_1&=V,\quad C_1=(V+4T)/9,\quad n_1=-V/3,\quad
 T=9w_1/2-(5-3r)V/2,\\
 V&=12((r+3)d S-k w_1),\qquad
 (2r+6)k S+2r d w_1=S/2 .
 \end{aligned}                                                    \tag{8}
$$
The last line follows by evaluating the force moments (3). If $d=0$, either $S=0$ or $b+3r+12=0$ by (1). Together with (6) at $j=1/2$ and (6)–(7) at $j<1/2$ these are the four alternatives in [the separation calculation](rank-separation.md).

Suppose $d\ne0$. If $S=0$ then (8) gives $w_1=V=T=0$. The scalar vector $\gamma_i/p_i$ would be mass-orthogonal to $p,q$, hence constant. This implies $p_i=\kappa\zeta_i$ with $\kappa\ne0$ and $\zeta_i^3=1$. Conjugating $\sum m_i\zeta_i=0$ gives $\sum m_i\zeta_i^2=0$, contradicting $\sum m_i p_i^2=1$. Otherwise divide coefficients at order $j$ by $S^j$ in the following comparison, so $S=1$. Equivalently normalize the variable in the formal identities, keeping the shifted leading amplitudes fixed. We get
$$
       V=-3(3r+12+b)/A,\qquad w_1=JV/12-A/(4r).                 \tag{9}
$$
The first necessary shape equation follows by squaring the signed relation $\sum m_i\gamma_i(d_i-T)=0$ twice.

For the second let $P_2=[P_u]_2,\ Q_2=[P_v]_2$. The potential at two uses $\Phi_2=-(3+VT)/2$ and
$$
 D(t)=\frac{2t^2+2w_1t-6}{t^2+r},\qquad
 \langle(t^2+r)D(t)^2\rangle=3-3/r-w_1 V/3.
$$
The latter equality follows from $-3\langle(t^2,t,1)D\rangle/2=(f_1,g_1,h_1)$. Thus (5) gives
$$
  P_2=-3/4-9/(4r)-V(w_1/4+T),\quad
  Q_2=9/4+9/(4r)+V(w_1/4+3T/2).
$$
The $B$ equation at its indicial root two forces $g_2=-3V(1-1/r)/4$. The equation for $K$ gives
$$
        4h_2=2\left(Q_2-27/(2r)-(r/2-1)V^2-2V w_1\right)/r.
$$
The combination $d g_2-k h_2$ is independent of $R_2$ in (3). Hence
$$
     4d g_2-4k h_2-6(r/H)(P_2-Q_2/r)
          -\frac{15}{2}\left\langle(d t-k)D(t)^2\right\rangle=0 .       \tag{10}
$$
The two shape equations are independent of the outside mass and the normal amplitudes. In particular the second did not require solving for the undetermined coefficient $B_2$.

## From separation to real shapes

If the three $\ell_i$ are distinct, [the separation argument](rank-separation.md) now proves that all three are real. In brief, in each of the five systems the product of the three normalized masses distinguishes the residual shape points. Complex conjugates have the same real product, hence the same unordered shape. The three normalized masses at a surviving point would be distinct, so conjugating cannot permute the lengths. The nonzero real potential fixes the common scale.

Take the labels $p,q$ real since the force matrix is now real symmetric and the mass metric positive. The signed lengths have negative product by $\ell_i^{-3}=-p_jp_k$, and they cannot all be negative by the potential. Write $\ell_1=x,\ell_2=y,\ell_3=-z$ with $x>y>0,\ z>0$ for this paragraph. In this case $S\ne0$ since the terms on one axis cannot cancel the single term on the perpendicular axis.

If $d\ne0$, (8)–(9) give a real value of $T/S$ in the original units. Since $p_i$ are proportional to $\ell_i^3$, the singleton term forces $T/S=d_3$. Thus $m_1\gamma_1(d_1-d_3)+m_2\gamma_2(d_2-d_3)=0$. The two-by-two minors of the columns $p,q$ are a common multiple of the complementary masses with alternating signs, by centering. Therefore $\gamma_1/p_1=\gamma_2/p_2$. Squaring gives $p_1^3=p_2^3$, contrary to $x>y$.

If $d=0$, use the signed-length parameterization of [the separation note](rank-separation.md). With
$$
 h_i=\ell_i^2(2\ell_i^3-\ell_j^3-\ell_k^3)
             -(\ell_j^2-\ell_k^2)(\ell_j^3-\ell_k^3),
$$
the quantities $m_i\ell_i^3$ are a common real multiple of $h_i$. We have $h_1>0$ directly from the formula, since $2x^5-x^2 y^3-y^5>0$ and the remaining terms are $(x^2-y^2)z^3+y^3z^2+z^5$. The common multiple is positive. Consequently $r>0$ by the signed area formula there, since $P>0$ and the masses are positive. The slopes are proportional by a single real factor to
$$
                 (y^3+z^3)/h_1,\quad -(x^3+z^3)/h_2,\quad
                            (x^3-y^3)/h_3 .
$$
The last two entries are negative. The sum of the first two is negative by
$$
 h_1(x^3+z^3)-h_2(y^3+z^3)
  =2(x-y)(x^4+y^4+(x+y)z^3)(x^3+x^2y+xy^2+y^3+z^3)>0.
$$
Their total sum and product have opposite signs. Thus $ra=c$ is impossible.

## Repetition of an inner length

If all three lengths agree the limiting force is scalar. Otherwise relabel so $\ell_1=\ell_2=L$. Then $p_1=p_2$ and commutation of the Gram and force requires $m_1=m_2$. This also follows from the expression for $h_i$ just used. Use the mass ratios $1,1,\kappa$ for the shape calculation and write $\ell_3=-tL$. The zero determinant condition gives $\kappa t^3=2$ and the nonzero eigenvalue divided by the first mass is $(2+\kappa)/L^3$. Therefore both $t^3,L^3$ are positive real. Since $2\kappa/L-1/(t L)>0$, both $L,t$ are positive real. Indeed the difference of two positive multiples of cube roots of unity is positive real only when both roots are one. The scalar $P>0$ requires $L^2(1-t^2/4)>0$, so $0<t<2$.

Put $Y=1+t^3$. With $p_1=p_2$ the labels $p,q$ are proportional by a common factor to $(1,1,-t^3),(\sqrt Y,-\sqrt Y,0)$. The two squared inner displacements give
$$
 r=Y t^2/(4-t^2)>0,\quad
       \{t_i\}=\{0,\sqrt Y,-\sqrt Y\},\quad
       d=0,\quad k=1/(Y+r).
$$
Here $S\ne0$. If the first correction occurs after $1/2$, (8) would require $Y=3r+12$ despite $Y<9$. A first correction below $1/2$ would contradict (7), since both coefficient polynomials there are positive for $0<z_0<1/4$. Thus the first correction has order $1/2$, and (6) gives
$$
              165r=75Y+272,\qquad
              60t^5-75t^3+128t^2-347=0.                       \tag{11}
$$
There is no other positive rational exponent below two solving (6). The other root in $z_0$ equals $8-12(1+r)/(Y+r)-1/4$. It is irrational, since rationality would give rational $Y$ by the nonconstant fractional linear relation in (11), then rational $t^2$ and rational $t$. The displayed primitive polynomial has no root modulo 19 and leading coefficient prime to 19. The first possible exponent outside the half-integer lattice would have to satisfy the same homogeneous equations as (6), since earlier products have half-integer exponents. Thus only half-integer powers enter through order two.

### The exceptional coefficient calculation

[check_rank_equal.py](check_rank_equal.py) substitutes series into (2)–(5) through order two. Normalize $R_{1/2}=1$ by dividing relative coefficients by powers of its nonzero value, absorbing its inverse square in the strength $S$. If the two leading reciprocal roots on vertices 1 and 2 have opposite signs, put $\tau=T/S$ and $\chi_2=\sum s_i d_i^2/S$. Then $\tau^2=-Yt^9,\ \chi_2=0$. If they agree then $\tau=0$ and $(Y-\chi_2)^2+\chi_2^2/t^9=0$. These follow from $d_i=\sqrt Y,-\sqrt Y,0$ and $\gamma_3^2/\gamma_1^2=-1/t^3$. In both cases $\sum s_i d_i^3/S=Y\tau$. This determines every exterior term needed by (4)–(5).

At each half-step the six equations (4) and two equations (5) are affine in the six new entries in the order $l,B,m,C,n,K$. At step one half add the normalization equation. At step one include the seventh unknown $S$. Through step three halves or until an inconsistency the coefficient columns have full rank. At step two the fourth column in zero-based numbering, that of $n$, is $2r$ times the column of $B$. Indeed these two entries affect the products only through $B/2+r n$ and their uncoupled equations are at indicial roots. The other five columns have full rank. Hence any residual in this last system is independent of the free coefficient.

The script uses the full rank-ten quotient defined by the degree-five equation in (11) and the relevant quadratic relation, with the latter made monic by inverting $1+t^9$ where needed. The coefficient basis uses powers $0$ through $4$ of $t$ times $1$ and the quadratic generator. All inverses are verified by multiplication matrices modulo 1009 and separately modulo 1013. In each computation the opposite signs give a unit inconsistency at three halves, and the matching signs at two. A pivot or residual with unit reduction is a unit in the characteristic-zero quotient because its multiplication determinant is nonzero and the quotient is free on the indicated basis after localization. No algebraic solution is assumed to reduce to a prime field. More explicitly, solve the chosen independent rows at each step, and evaluate every remaining row on that solution. Even if a previous residual only vanishes after reduction, every true solution must obey the chosen rows, and the later unit residual rules it out. This treats the repeated case and completes the local argument.

## Verification

Run `python3 -B check_rank_equal.py` for (11) and `python3 -B check_rank_separation.py` for the distinct case. The latter includes the checks of (7), (9), the polynomial remainder representing $D(t)$ and the moment in (10). See [rank-separation.md](rank-separation.md) for dependencies, degree bounds, and the exact tests on the projected points.
