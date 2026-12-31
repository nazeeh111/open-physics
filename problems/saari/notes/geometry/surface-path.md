# A three-zero path at infinity is impossible on a four-body distance surface

Suppose a spatial four-body Newtonian constant-inertia orbit has a two-dimensional complex signed distance closure. No component at infinity can have precisely three homogeneous zero edges forming a path. The main argument uses the [active-force identity](path-active.md) and the [local expansion in the shape ratio](path-local.md). These two steps apply to arbitrary positive masses. The earlier rank and elimination checks, included for independent comparison, use algebraically independent mass ratios.

## Null edges and a test for an active middle force

Order the zero path $12,23,34$, with scaled relative vectors $u,d,v$ in that order, oriented toward the higher label. Use $z$ the reciprocal of a maximal length, multiply all position vectors by its initial value and use the [divisorial time scale](two-zeros.md) $h=z^\gamma$. As in [surface-star.md](surface-star.md), the three vectors are null at the limit. Their three pairings obey one linear inertia equation, and otherwise vary projectively along a whole line. Indeed the three remaining squares are independent linear combinations of the three pairings, before imposing inertia, and their projective image has dimension one. In particular all three pairings are nonzero at a generic point. Thus the limiting Gram matrix $G$ is invertible. We use primes for derivatives in rescaled time unless specified.

The relative mass metric and force coefficients in this ordered basis are
$$
  T_{ij}=\frac{(m_1+\cdots+m_{\min(i,j)})
                   (m_{\max(i,j)+1}+\cdots+m_4)}{m_1+\cdots+m_4},
 \quad B=T^{-1}\operatorname{diag}(m_1m_2,m_2m_3,m_3m_4),
              \quad 1\le i,j\le3 .
$$
The leading equations for the three columns $x_i$ are
$$
              x_i''=-\sum_j B_{ij} f_j x_j,\qquad
              f_j=(h^2/r_{j,j+1}^3)_0 .
$$
Each scaled inverse cube is bounded by invertibility. Call it active when its initial reduction is nonzero. A zero reduction vanishes as a time series by the order bounds on all scaled time derivatives.

Suppose $f_2$ is active. The first and third columns have only one off-diagonal term in their equations. Differentiating $x_i^2=0$ twice gives
$$
      \frac{(x_1')^2}{B_{12}G_{12}}=
      \frac{(x_3')^2}{B_{32}G_{32}}=f_2 .
$$
The derivative of each side divided by $f_2$ then gives the additional condition
$$
 \frac{3x_1'\cdot x_2+x_1\cdot x_2'}{G_{12}}=
 \frac{3x_3'\cdot x_2+x_3\cdot x_2'}{G_{32}} .
$$
The [active middle calculation](path-active.md) now gives a contradiction with no mass restrictions. For an independent check at generic masses, use the two inertia and angular quadrics (2) and the same four velocity parameters as in [surface-star.md](surface-star.md). Adding a common radial velocity does not affect either displayed equality. The projective parameter vector cannot vanish, since a purely radial velocity gives $f_2=0$. At $(m_1,m_2,m_3,m_4)=(2,3,5,7)$ and $G_{12}=1,G_{13}=3,G_{23}=7253$ modulo $8191$, the four homogeneous equations generate all 35 monomials of degree four. This is verified by [check_surface_path.py](check_surface_path.py). The nonzero minor argument of the star test excludes this case at the generic point in characteristic zero.

## Leading motion when the middle force is inactive

Use the binary masses
$$
   M_A=m_1+m_2,\quad M_B=m_3+m_4,\qquad
   a=m_1/M_A,\quad c=m_4/M_B,\quad
   \mu_A=a m_2,\quad \mu_B=c m_3 .
$$
Let $w=d+a u+c v$ be the displacement of the center of 34 from the center of 12. The vectors $u,v,w$ are null in the leading motion. The first two are subject to separate scalar forces and the last has zero acceleration. Each therefore stays on its initial null line by differentiating the zero square. Write
$$
     u_0=A u_*,\quad v_0=B_1 v_*,\quad w_0=D w_*,
  \qquad X=u_*\cdot w_*,\quad Y=v_*\cdot w_*,\quad R=u_*\cdot v_* .
$$
The stars denote initial reductions. Each factor is one initially and $D$ is affine. The three pairings are nonzero because the three null vectors are independent. The zero square of $d$ gives
$$
       \frac{YD}{aR A}+\frac{XD}{cR B_1}=1.                       \tag{1}
$$
The initial ratio $Y/(aR)$ is transcendental over the mass field because the pairings vary on the line (1) at initial time.

At least one end force is active. Otherwise all three factors are affine and the reciprocal relation (1) implies all three are equal. As explained for the star, common scaling gives zero derivative on the residue field. Zero acceleration on a full-rank limiting frame would then force $\gamma=0$ with all forces inactive, impossible by nonzero potential. If just one end force is active it must come from a physical unit since potential poles must cancel. The other lengths have poles, so the active unit is constant to leading order by the potential. The corresponding position factor solves a nontrivial constant-frequency oscillator equation. This contradicts (1), which expresses it rationally in two affine factors.

Thus both ends have the same physical order $p\ge0$ and $\gamma=3p/2$. Put
$$
  r_{12}=z^p R_A,\qquad r_{34}=z^p R_B,\qquad
     r_{23}=z^b L,\qquad -1<b<p.
$$
Here $R_A,R_B,L$ are units. Put
$$
                   y=\frac{YD}{aR A},\qquad 1-y=\frac{XD}{cR B_1}.
$$
This $y$ varies in scaled time. Otherwise (1) would force $A=B_1=D$ identically, contradicting active forces.

The scalar radial equation for $P=R_A^2$ follows by three derivatives of $u^2$:
$$
  P'''-2M_A(1/R_A)'=
      2m_3 z^{p-3b-2}\left[(L^{-3}u\cdot d)'
                                +2L^{-3}u'\cdot d\right]+O(z^{1+p}).
                                                                    \tag{2}
$$
For $Q=R_B^2$ interchange the binary indices, $u,v$ and $m_3,m_2$. Write $J=p-3b-2$. By (1),
$$
   u_0\cdot d_0=-(c/a)B_1 D Y,\qquad
   v_0\cdot d_0=-(a/c)A D X .
$$
If $J<0$, the two brackets must vanish at the limit. This makes $A^2 B_1 D/L_0^3$ and $B_1^2 A D/L_0^3$ constant, contradicting nonconstant $y$.

If $J>0$, the leading physical factors $R_A,R_B$ are constant. For $p=0$ this follows from the two scalar Kepler equations in (2) and the constant reciprocal sum, as follows. Normalize $x=W_A/(UR_{A,0})$, $v_1=W_B/(UR_{B,0})=1-x$ and use the scaled time and $g$ below. Then $(x^{-2})'''=2x'$ and $(v_1^{-2})'''=2g v_1'$. Integrating once, multiplying by the derivative of the inverse square, then integrating again gives $(x')^2=x^4(C+2x+D x^2)$ and $(v_1')^2=v_1^4(E+2g v_1+F v_1^2)$ for constants $C,D,E,F$. A varying $x$ would give a common nonzero polynomial of degree at most six with roots zero and one each of multiplicity at least four. For $p>0$ the two radii are proportional with negative real ratio, so the two equations again require constant radii. Now $A,B_1$ solve nontrivial constant-frequency oscillator equations and $D$ is affine. The reciprocal identity (1) is impossible. If the two frequencies are incommensurate the exponentials are algebraically independent, and if $D$ varies then it is independent of the exponentials. Otherwise $D=1$ and the identity has form $\alpha/A+\beta/B_1=1$ with $\alpha,\beta\ne0$. Thus $(A-\alpha)(B_1-\beta)$ is a nonzero constant in a Laurent polynomial ring. Neither factor is a unit since it contains a nonzero constant and at least one nonconstant monomial. This excludes $J>0$.

## The critical middle force

Now $J=0$. Write $W_A=m_1m_2,\ W_B=m_3m_4$. Let $U_*=U$ for $p=0$ and $U_*=1$ otherwise. The leading binary reciprocals satisfy
$$
       x=W_A/(U_* R_{A,0}),\qquad v_1=W_B/(U_* R_{B,0})=e-x,
 \quad e=\begin{cases}1,&p=0,\\0,&p>0.\end{cases}
$$
Scale the time variable by $\sqrt{M_A(U_*/W_A)^3}$, so the leading factors satisfy
$$
             A''=-x^3 A,\qquad B_1''=-g v_1^3 B_1,\qquad D''=0,
                       \qquad g=\frac{M_B W_A^3}{M_A W_B^3}.
$$
The parameter $g$ is positive. Only in the alternative elimination at the end do we assume that it is transcendental, which holds at algebraically independent mass ratios. We work as identities of functions, allowing division by $y'$ since $y$ is nonconstant. Put
$$
 \begin{split}
   q&=1-y,\quad M=y x^3+q g v_1^3,\quad N=y x^2-q g v_1^2,\\
   H&=-y q M/2,\qquad \Lambda=y x^3/H+2/y,\qquad
   k=\frac{D'}{D y'},\qquad B_2=\Lambda-2k .
 \end{split}
$$
Substitute $A$ proportional to $D/y$ and $B_1$ proportional to $D/q$. Their two accelerations give
$$
 (y')^2=H,\qquad
 y''/(y')^2=B_2,\qquad \frac{dk}{dy}=k(k-\Lambda).              \tag{3}
$$
In particular $H\ne0$. If $N\ne0$, then $H_x=-3yq N/2\ne0$, and the derivation $\partial=d/dy$ on functions of $x,y,k$ is
$$
             \partial=\partial_y+\frac{2B_2 H-H_y}{H_x}\partial_x
                                 +k(k-\Lambda)\partial_k .         \tag{4}
$$

Define two scalar expressions using this derivation, or ordinary $d/dy$ along the solution if $N=0$:
$$
 \begin{split}
    P_A&=1/x^2,\quad P_B=1/(g v_1^2),\\
    h_A&=(\partial+2B_2)(\partial+B_2)\partial P_A
                                   -2\partial x/H,\\
    h_B&=(\partial+2B_2)(\partial+B_2)\partial P_B
                                   -2\partial v_1/H .
 \end{split}
$$
These are the two left sides of (2), multiplied by their reduced masses and divided by $(y')^3$ and the same nonzero constant, by the chain rule. With
$$
             Z=-2 m_2m_3 acR\, A B_1/(U_* L_0^3)
$$
the two leading right sides in the same units are
$$
  (y')^3 h_A= y Z'+(2y D'/D-y') Z,\qquad
  (y')^3 h_B= q Z'+(2q D'/D+y') Z .
$$
For instance the coefficient inside the derivative on the first right side before the product rule is $-2m_2m_3 c B_1 D Y/(U_* L_0^3)=yZ$. Consequently $Z=(y')^2 [y(h_A+h_B)-h_A]$. Adding the two equations gives the necessary constraint
$$
        \mathcal E=(\partial+2B_2+2k)\big[y(h_A+h_B)-h_A\big]
                                  -(h_A+h_B)=0.                    \tag{5}
$$

Equation (5) is impossible by [the local expansion](path-local.md), which uses (3) directly even when $N$ vanishes. This completes the proof for arbitrary positive masses.

## An independent elimination for generic mass ratios

The identities are homogeneous with respect to the common mass scale and independent of the actual conserved values. We require them only at transcendental $y$ over the mass field. Equivalently we may use the field $\mathbb Q(g,y)$ for elimination. In the following computations $x,k$ are the two polynomial variables.

Put $D_*=3yq M N$, and $\Delta=D_*\partial$ as in (4). This is a polynomial derivation. The integer polynomial
$$
                g(xv_1)^6 D_*^7\,\mathcal E
$$
is formed by the product rule. Divide out all factors in the list $x,v_1,y,q,g,M,N$ that divide it as polynomials, and remove the integer content. Call the result $E$. Apply $\Delta$ and the same factor removal twice more, giving $F,G$. In particular these three polynomials must vanish on any solution with the stated factors nonzero.

For $e=0$ we have $N=M/x\ne0$. The polynomials $E,F$ are independent of $x$, of degrees four and five in $k$. At $y=2,g=5$ modulo $8191$ their Sylvester determinant is $6189$, nonzero. Thus they cannot have a common root at our generic coefficients.

For $e=1$ the bidegrees in $(x,k)$ of $E,F,G$ are $(27,4),(32,5),(37,6)$. The polynomials before dividing out factors have the same orders in $x,v_1,N$ as after, and no such factor was removed. In $F,G$ the full $x$ degrees $27+5,\ 32+5$ are attained, so no nonconstant-in-$x$ factor was removed upon differentiating $E,F$. Write
$$
                   P=\operatorname{Res}_k(E,F),\qquad
                   Q=\operatorname{Res}_k(E,G).
$$
The degree bounds $263,310$ in $x$ follow immediately from the Sylvester matrices. At $y=2,g=5$ modulo $8191$ both bounds are attained. At this same specialization the greatest common divisor has degree 88. Thus the generic greatest common divisor has degree at most 88, by the rank of the Sylvester matrix in $x$ at the specialization.

We next show that all 88 possible degrees are already needed at excluded factors. This step is necessary. A single specialized gcd supported on excluded factors, by itself, would not prove the generic exclusion.

## Forced factors

All orders in this paragraph concern the polynomial variable $x$, over the field $\mathbb Q(g,y)$. The factors $x,v_1,M,N$ are pairwise coprime and squarefree, as is immediate from their formulas.

**The two single-coordinate factors.** Near $x=0$ use $r=\partial x$ in place of $k$. It is an affine coordinate change with nonzero linear coefficient there by (4). Give $x$ weight two and $r$ weight one. The derivation lowers weighted order by at most one. Indeed $\partial x=r$ and $\partial r$ is regular. The largest possible loss in (5) is four derivatives of $1/x^2$ of weight $-4$. Thus $E$ has weighted order at least $12-4-4=4$, from the factor $x^6$. The next two polynomials have orders at least three and two. Replacing $x$ by $t^2$ and $r$ by $t R$ and comparing factors in the Sylvester determinant, $P$ has order at least $(4\cdot5+3\cdot4-4\cdot5)/2=6$ in $x$ and $Q$ at least $(4\cdot6+2\cdot4-4\cdot6)/2=4$. We used the change-of-variable factor $t^{ab}$ for a resultant of degrees $a,b$. Interchanging the two coordinates gives the same bounds at $v_1=0$.

**The cubic factor.** The coefficient of $k^j$ in each of $E,F,G$ is divisible by $M^{j-1}$ for $j\ge1$. The script checks this by exact integer division. Therefore $M E(K/M)$ and its counterparts for $F,G$ are polynomials in $K$ whose constant coefficients vanish modulo $M$. Their two resultants are divisible by $M$. Removing the change-of-variable factors shows $P$ is divisible by $M^{4\cdot5-4-5+1}=M^{12}$ and $Q$ by $M^{4\cdot6-4-6+1}=M^{15}$.

### The quadratic factor and the case $N=0$

Use $t=\partial x$ and solve (3) in the other direction:
$$
    k=K(x,y,t)=\frac14\left(2\Lambda-
                      \frac{(\partial_y+t\partial_x)H}{H}\right),\qquad
    K_t=-\frac{3N}{4M}.
$$
Define
$$
    B(x,y,t)=-\frac{4M}{3}\left[K(K-\Lambda)
                                  -(\partial_y+t\partial_x)K\right],
    \qquad C=N_y+tN_x .
$$
The last identity of (3) gives $N\partial t=B$. At every simple root of $N$ the quadratic in $t$ given by $B$ has two distinct roots. At both, $C\ne0$ and $B_t-jC\ne0$ for $j=1,2,3$. These are generic polynomial tests, checked at $y=2,g=-8$ with the two simple roots $x=2/3,2$ by [path_n.py](path_n.py). In particular if $N=0$ identically along a solution, then $C=B=0$, impossible. This closes the case omitted in (4).

Fix either simple root of $N$ and let $n=N$ be its local parameter. The coefficient field can be extended by the algebraic roots just described. The local derivation is
$$
                 \partial=\partial_y+C\partial_n+(B/n)\partial_t ,
$$
where $\partial_y$ now holds $n,t$ fixed. Thus $\partial$ lowers order by at most one. Since $\partial P_A,\partial P_B$ are regular in $n,t$, the fourth derivatives in (5) have poles of order at most three. The factor $D_*^7$ then proves
$$
              E(x,K)=n^4 E_*,\quad F(x,K)=n^4 F_*,
                           \quad G(x,K)=n^4 G_*
$$
with all three starred polynomials in $t$ regular in $n$. For the latter two use that $\Delta$ preserves order, that the substitution $k=K$ intertwines the two derivations, and that no factor $N$ was removed.

At each of the two roots $t_0$ of $B$ at $n=0$ there is a polynomial $T=t_0+t_1n+t_2n^2+t_3n^3$ satisfying
$$
          B(x,y,T)-n(\partial_y T+C(x,y,T)\partial_n T)=O(n^4).
$$
Successive coefficients solve linear equations with multipliers $B_t-jC$ at the initial root. These are invertible as checked above. Consequently restricting a rational expression of pole order at most $a$ to $t=T$ before or after applying $\partial$ changes its derivative by $O(n^{3-a})$. This follows from the chain rule, since its $t$ derivative has the same pole bound when the coefficients are Laurent series in $n$ and polynomial in $t$. In particular all successive derivatives through the fourth of $P_A,P_B$ evaluate to regular expressions along $T$. The last differentiation acts on expressions of pole order at most two before restriction, and the restricted derivation $\partial_y+C(x,y,T)\partial_n$ preserves regularity. Hence $\mathcal E(T)$ is regular and $E_*(T)=O(n^3)$. The scaled derivation $\Delta$ preserves divisibility by $n^3$ after restriction to $T$ on regular expressions, with error $O(n^4)$. Thus also $F_*(T),G_*(T)=O(n^3)$.

The two resulting polynomial substitutions $T$ have distinct constant coefficients. Evaluation at them modulo $n^3$ is surjective onto two copies of the local coefficient ring modulo $n^3$, already using linear polynomials in $t$. The image of the Sylvester matrix of either starred pair lies in its kernel. Equivalently change the target basis so its first two coordinates are those evaluations, using the invertible difference of the constant terms. Two rows are divisible by $n^3$. Hence both starred resultants are divisible by $n^6$.

Finally substituting the affine $k=K(x,y,t)$ with linear coefficient of order one multiplies the resultant by order $ab$ for degrees $a,b$. Factoring $n^4$ from both inputs adds $4(a+b)$ to the order on the substituted side. Thus $P,Q$ have orders at least $4(4+5)-4\cdot5+6=22$ and $4(4+6)-4\cdot6+6=22$ at each root of $N$.

Together these arguments force the common divisor
$$
                        x^4 (1-x)^4 M^{12}N^{22}
$$
of degree $4+4+36+44=88$. This exhausts the specialization bound. As every factor is excluded on a solution, the critical clock is impossible.

## Computational scope

[The integer script](path_exact.py) takes argument 0 for shrinking binary lengths and 1 for units. It constructs the numerator of (5) using sparse integer coefficients, with the four exponents packed into distinct bytes. The initial numerator has partial degrees at most $(45,29,4,15)$, and the two derivatives only add at most $(5,4,1,2)$ each before reduction. The byte encoding therefore has no exponent carry. For the two univariate resultants the script evaluates the Sylvester determinants modulo $8191$ at consecutive points starting with zero through the respective degree bound and interpolates by forward differences. The prime exceeds both degree bounds. It also verifies the gcd and exact factor multiplicities at that specialization. The inference to characteristic zero uses the preceding degree bounds and universal local factors. It does not use a finite search for physical trajectories.
