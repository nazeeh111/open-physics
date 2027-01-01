# A spatial restricted theorem with two circular primaries

**Theorem proposed for review.** Let two positive Newtonian primaries move on their circular relative equilibrium. A massless test particle moves without collision in three-dimensional space. In the frame rotating with the primaries, with their center of mass as origin, suppose
$$
                  F(t)=\frac{\omega^2}{2}|q(t)|^2+
                   G\sum_{j=1}^2 \frac{m_j}{|q(t)-a_j|}
$$
is an exponential polynomial on a nonempty open interval, including a possible constant term. Then the test particle is stationary in this frame. In particular it is in the primary plane.

The squared norm includes the **vertical coordinate**. The usual Jacobi potential instead uses squared distance to the axis. This choice of $F$ is dictated by the scalar inertia of a small positive third mass. In the plane, [Zhou’s November 2026 preprint](https://arxiv.org/abs/2611.33570) treats constant amended potential for arbitrary positive centers. The [planar extension](restricted-plane.md) treats exponential polynomials. The spatial calculation below uses that there are two primaries. It allows arbitrary mass ratio, including equal masses, and no commensurability assumption.

An exponential polynomial means $\sum_\nu p_\nu(t)e^{\nu t}$ with a finite set of distinct complex exponents and nonzero polynomial coefficients. Because $F$ is real, conjugation preserves the set of exponents and pairs conjugate coefficients. The last step of the proof will need this symmetry.

## 1. Variables and strategy

Normalize the distance between primaries, total primary mass and $G$ to one, so $\omega=1$. Let the masses be $\alpha,\beta>0$ with $\alpha+\beta=1$. The primary positions have first coordinates $a=-\beta$, $b=\alpha$, with all other coordinates zero. Write $q=(x,y,z)$ in the rotating frame, $z$ vertical, and use the following functions of the positions:
$$
 \begin{aligned}
 R&=x^2+y^2+z^2,\qquad S=y^2+z^2,\qquad
 r^2=R-2ax+a^2,\qquad s^2=R-2bx+b^2,\\
 A&=\alpha/r^3+\beta/s^3,\quad B=\alpha a/r^3+\beta b/s^3,
 \qquad P=(1-A)x+B .
 \end{aligned} \tag{1}
$$
Lengths are positive on the real arc. The complex identities use bilinear squares. A prime or $D$ denotes differentiation in physical time. The equations are
$$
 x''=2y'+P,\qquad y''=-2x'+(1-A)y,\qquad z''=-Az . \tag{2}
$$
The Jacobi identity and two formulas for the observable are
$$
 \begin{aligned}
 x'^2+y'^2+z'^2+z^2 &= 2F+C,\\
 F &=R/2+\alpha/r+\beta/s,\\
 F+\alpha\beta/2 &= \alpha h(r)+\beta h(s),\qquad
                           h(u)=u^2/2+1/u.
 \end{aligned} \tag{3}
$$
Here $C$ is constant. The first equality follows by differentiating both sides using (2). The last uses $R=\alpha r^2+\beta s^2-\alpha\beta$. Also $x=(a+b+r^2-s^2)/2$.

We may assume $z$ is not identically zero, since the planar case is covered separately. All functions initially mean germs on the real arc. Take as ground field $K$ the field generated over $\mathbb C$ by $t$, the exponentials occurring in $F$, and $e^{it}$. It is closed under $D$. We prove first that all positions are algebraic over $K$, by approaching a simultaneous zero of $r,s$ **over this field**. We then approach a pole of $F$ in the base field. These are algebraic operations on identities, with no assumption about the path of the test particle in complex time.

If $F$ is constant, use the smaller ground field $K=\mathbb C$ for the first step. We will only need algebraicity of the distances in that case.

## 2. A simultaneous zero over the ground field

Assume for contradiction that $r$ is transcendental over $K$. Let $k=\beta/\alpha$ and $E=(F+\alpha\beta/2)/\alpha$, a nonzero field element. Over an algebraic closure of $K$ the equation
$$
                         h(r)+k h(s)=E
$$
is irreducible as a cubic in $s$ after clearing denominators over the rational function field in $r$. Otherwise it has a rational root $s=M(r)$. Comparison of degrees of rational maps gives $\deg M=1$. The distinct pole orders of $h$ at infinity and zero force $M(r)=cr$, and comparison of the constant terms would give $E=0$. It follows that we can select the branch
$$
 s=-k r(1+Er+O(r^2)),\qquad
 \frac{\partial s}{\partial r}=-k(1+2Er+O(r^2))
                                                        \tag{4}
$$
at $r=0$. It exists by solving for $s/r$ at $-k$, a simple root of the equation multiplied by $r$. Here and below orders are in $r$. Coefficients of (4) lie in $K$. The notation $O(r^j)$ means terms of order at least $j$ in the relevant series field. The partial derivative fixes $K$.

We explain why other variables may be treated in Puiseux series near this branch. Where $S\ne0$ put
$$
 W=(z y'-y z')/S,\quad y'=y S'/(2S)+zW,\qquad
 x'^2+\frac{S'^2}{4S}+S W^2+z^2=2F+C .                   \tag{5}
$$
Here $S$ is a unit at (4) with value $-1/4$. Differentiating the potential twice and substituting (2)–(3) gives
$$
 \begin{aligned}
 F''={}&Q+3(\alpha r'^2/r^3+\beta s'^2/s^3)\\
       &+2P y'-2(1-A)y x'+(1-A)(2F+C-2z^2),\\
 Q={}&P^2+(1-A)^2 S .
 \end{aligned}                                           \tag{6}
$$
Indeed $F'=(1-A)R'/2+B x'$, and $-A' R'/2+B'x'=3\sum m_j r_j'^2/r_j^3$. The coefficient without the factor three of $r'^2$ in that sum, after eliminating $s'$, is
$$
      T=\alpha/r^3+\beta s_r^2/s^3=-\alpha E/r^2+O(r^{-1}).
$$
In fact the exact identities
$
 s_r=-\frac{h'(r)}{k h'(s)},\qquad
 s'-s_r r'=\frac{E'}{k h'(s)}
$
show directly that $s'=s_r r'+O(r^2)$, with both affine coefficients in $K(r,s)$. Both $x'$ and $S'$ are affine in $r'$ over $K(r,s)$.

By (5), equation (6) solves for $W$ as a quadratic polynomial in $r'$ over $K(r,s,y,z)$, with nonzero quadratic coefficient $-3T/(2Pz)$. Substitution into (5) gives an equation of degree four with nonzero leading coefficient. Thus $r'$ and $W$ are algebraic over $K(r,s,y,z)$. Also $z^2=S-y^2$. If $y$ is transcendental over $K(r,s)$, include it as a new independent coefficient in the series. Otherwise work over an algebraic closure of $K$ alone. In either case the branch (4) extends to the finite algebraic data by the characteristic-zero Newton–Puiseux theorem. This gives no restriction on possible poles of $y$ when it is algebraic over $K(r,s)$.

For differentiation of these series use $r'\partial_r$ and the derivative on coefficients, adding $y'\partial_y$ when $y$ is an independent coefficient. These rules apply to algebraic elements by uniqueness of differentiation of separable extensions. More explicitly take the partial derivations on the coefficient field, extended to its algebraic closure, and apply them coefficient by coefficient before multiplying by $r'$ or $y'$. The chain rule agrees on the base variables, hence on their algebraic extensions. This is enough even when one of the multipliers has a pole.

For reference the leading coefficients in (1) and (6) are
$$
 \begin{aligned}
 P&=P_0 r^{-3}+O(r^{-2}),\qquad P_0=-\alpha(1+k^{-2})/2,\\
 A&=A_0 r^{-3}+3\alpha k^{-2} E r^{-2}+O(r^{-1}),\qquad
 A_0=\alpha(1-k^{-2}),\\
 Q&=(P_0^2-A_0^2/4)r^{-6}+O(r^{-5})
     =\alpha^2 k^{-2}r^{-6}+O(r^{-5}).
 \end{aligned} \tag{7}
$$

## 3. No branch over the simultaneous zero

### Bounded transverse coordinates

Suppose $y$ is bounded. Then $z$ is bounded too. Write $\operatorname{ord}r'=1-c$ with $c$ rational. If $r'$ vanishes identically all the terms in (6) except $Q$ have order at least $-3$ by (4)–(5), impossible. Otherwise
$$
 x', S'=O(r^{\min(0,2-c)}),\qquad W,y',z'=O(r^{\min(0,2-c)})
$$
by (4) and (5). The term $3T r'^2$ has order $-2c$, and the remaining two terms in the expanded velocity sum in (6) have orders at least $-c$ and $1$. The last three terms outside that sum and $Q$ have orders at least $-3+\min(0,2-c)$. Comparing with (7) forces $c=3$.

Now $r'=\sigma r^{-2}+\cdots$ with $\sigma\ne0$, and differentiation of coefficients has order cost at most one because $y'=O(r^{-1})$ in the independent-coefficient case. Thus on a leading term $X r^j$ with $X$ a coefficient, two differentiations give
$$
             j(j-3)\sigma^2 X r^{j-6}+o(r^{j-6}).
$$
Apply this to $x-(a+b)/2=(r^2-s^2)/2$. If $k\ne1$, it starts at $j=2$ and $x''$ has order $-4$, whereas $2y'+P$ has order $-3$. If $k=1$, it starts at $j=3$ with coefficient $-E$, so $x''$ has order **strictly greater** than $-3$, again impossible. This also eliminates the case of $y$ transcendental over the distance field, since it was chosen as a bounded independent coefficient.

### Hidden poles in the two transverse coordinates

It remains possible that $y,z$ have poles of the same order $d>0$, with leading coefficients $Y,Z$ satisfying $Y^2+Z^2=0$. Here they are algebraic over $K(r,s)$, so coefficients are differentiated without loss of order. The equation $z''=-Az$ requires $c>0$, and for $r'=\sigma r^{1-c}+\cdots$ it gives
$$
 d(d+c)\sigma^2 r^{-2c}\sim -A .
$$
Thus $c=3/2$ for unequal masses and $c=1$ otherwise, by (7). Since $x''=O(r^{2-2c})$, the term $2y'$ must cancel $P$ at order $-3$. Hence $d+c=3$ and $2d\sigma Y=P_0$.

In (5), $W\sim -d\sigma(Y/Z)r^{-c}$ and the orders of $x'^2$ and $S'^2$ are at least $4-2c$. For equal masses $d=2>c$, so $z^2$ has a unique uncancelled pole of highest order. For unequal masses $c=d=3/2$ and cancellation requires
$$
               Y^2=9\sigma^2/16,\qquad
               A_0=-(9/2)\sigma^2,\qquad P_0=3\sigma Y .
$$
This would give $P_0^2=A_0^2/4$, contrary to (7).

We conclude that $r$ and therefore $s$ are algebraic over $K$. When $F$ is constant this makes $R,x,S$ constant. The first equation of (2) makes $y$ affine in physical time, while $z''=-Az$ with $A>0$ constant. The identity $y^2+z^2=S$ extends for these elementary functions to all real times, forcing $y$ constant and then $z=0$. Thus the constant case is settled.

When $F$ is nonconstant, $R,x,S$ are algebraic and $y'$ is algebraic by (2). If $A\ne1$ as a function, the second equation gives $y$ algebraic and then $z$ algebraic. If $A=1$ identically, $z''=-z$ gives $z\in K$ and $y^2=S-z^2$ is algebraic. This proves the finite extension assertion.

## 4. A pole from the frequency lattice

The [real escape argument](restricted-plane.md) excludes a nonconstant ordinary polynomial. Suppose at least one nonzero exponent occurs. Use the finitely generated additive group of exponents including $i$. Identify its integer lattice with the exponents of Laurent monomials as in the planar proof. The field $K$ is the corresponding rational function field over $\mathbb C(t)$. Every nonzero vertex in the convex hull of the support of $F$ **together with the origin** can be selected as the unique lowest exponent by a primitive integer functional. The lowest value is then negative. The corresponding expansion in a monomial variable $u$ embeds the finite extension into Puiseux series over the algebraic closure of the remaining variables and $t$. Now $Du$ is a constant times $u$. **Differentiation never lowers order**, and it induces a derivation on the leading homogeneous terms. The leading term $F_0$ of $F$ satisfies
$
 D F_0=\lambda F_0,\qquad \lambda=\nu+p_\nu'/p_\nu
$
for the selected nonzero complex exponent $\nu$. In particular $D^3F_0\ne0$.

The nonzero function $z$ satisfies $A=-z''/z$, so $A$ is bounded. If a length tends to zero, both lengths must tend to zero at the same order $l>0$. Then $x,R$ are bounded, $S$ is a unit, and $B$ has pole order $3l$ since $a\ne b$. By (2) $y'$ has pole order $3l$, so $y,z$ have poles of order at least $3l$. But $W$ in (5) is bounded by the formula $W=(y'-yS'/(2S))/z$ since $y,z$ have the same pole order. In (5) the term $z^2$ cannot be balanced by $2F+C$ of pole order at most $l$.

Thus both reciprocal lengths are bounded. It follows that $R$ has a pole, with leading term $2F_0$. Use the exact identity
$$
       R'''=-4A R'-2A'R+6B x'-4B y+2B'x . \tag{8}
$$
For instance, the square of the inertial velocity in rotating coordinates is $V^2=(x'-y)^2+(y'+x)^2+z'^2$. It satisfies $(V^2)'=-A R'+2B(x'-y)$. Differentiating $R''=2V^2-2AR+2Bx$ gives (8).

If both lengths have poles, $A,B$ have positive order or vanish. The first two equations in (2) successively give $y'=O(\max(1,|x|))$ and $y=O(\max(1,|x|))$ in order notation, since $1-A$ is a unit. If $x$ has pole order at most that of $R$, every term on the right of (8) has strictly higher order than $R$. If $x$ has larger pole order $l$, both lengths have pole order $l/2$ since $a,b$ are nonzero. The coefficients $A,B$ have order at least $3l/2$, giving the same conclusion. This contradicts the leading term $2D^3 F_0$ on the left.

Exactly one length is therefore a unit. Call its center $a$ and the other $b$, with masses $\alpha,\beta$, interchanging the names here if needed. Write $r$ for the unit and $s$ for the other length. Then $R\sim2ax$, $s^2\sim 2(a-b)x$. The leading values of $A,B$ are $A_*,aA_*$ with $A_*\ne0$. Equation (8) shows that $y$ has at most the pole order of $x$ because $B$ is a unit. The same holds for $z$ by $R=x^2+y^2+z^2$.

## 5. The possible frequency is forced

Let $X,Y,Z$ be the terms of $x,y,z$ at the order of $x$, allowing zero for the latter two. Write $v=(X,Y,Z)$, $Jv=(-Y,X,0)$ and $\nabla=D+J$. We have
$$
 X=F_0/a,\qquad DX=\lambda X,\qquad v\cdot v=0,\qquad
                         \nabla^2 v=-A_* v.
$$
In the last equation the translation term $B$ has higher order. Differentiating the null square twice gives $v\cdot\nabla v=(\nabla v)^2=0$. In complex dimension three the orthogonal null vectors are proportional, since a totally isotropic subspace has dimension at most one. Write $\nabla v=\tau v$ and $\xi=Y/X$. The two horizontal components and the acceleration yield
$$
        \tau=\lambda-\xi,\qquad D\xi=-1-\xi^2,\qquad
        A_*=-D\lambda-1-\xi^2-(\lambda-\xi)^2.
$$

Take terms of order $X$ in (8) and divide by $2a X$. This gives
$$
                 D^2\lambda+3\lambda D\lambda+\lambda^3+A_*\lambda+D A_*+2 A_*\xi=0.
$$
Substitution of the preceding identities reduces the left side to $2\xi-3\lambda$. Thus $\xi$ is rational in $t$. The equation $D\xi=-1-\xi^2$ forces $\xi=\pm i$. Indeed any other solution makes $(\xi-i)/(\xi+i)$ a nonzero rational function with constant nonzero logarithmic derivative, impossible at infinity. Therefore $\lambda=\nu=\pm 2i/3$ with matching sign, $p_\nu$ is constant and $A_*=1/9$.

This applies at every nonzero vertex of the enlarged exponent polytope. There are at most two such vertices, because distinct lattice monomials have distinct exponents. There are exactly two since $F$ is real, so both conjugate exponents occur. Every exponent is collinear with the lattice vector of exponent $2i/3$. The vector of exponent $i$ is on that same rational line. The exponent group therefore has rank one, and all exponents are imaginary with rational frequencies between $-2/3$ and $2/3$.

## 6. The coefficient that has no conjugate partner

Choose the vertex of frequency $2/3$. Expand in $u=e^{-it/3}$ at $u=0$ with rational powers, after finite base change if needed. Indeed $u$ is in $K$ and $K$ is algebraic over $\mathbb C(t,u)$ by the rank-one conclusion. The coefficients are algebraic functions of $t$ and
$
 D=-(i/3)\mathcal D,\qquad \mathcal D=u\partial_u+3i\partial_t .
$
In Section 5 the leading coefficient of $F$ was proved constant. Thus $X$ has order $-2$ with constant coefficient. The leading value of $H=9A$ is one.

Put
$$
 P_1=x-iy,\qquad Q_1=x+iy,\qquad H=9A,\qquad
 T=9\beta/s^3,\qquad d=a-b\ne0 .
$$
The exact equations, with $9B=aH-dT$, are
$$
 \begin{aligned}
 (\mathcal D+3)^2P_1&=HP_1-aH+dT,\\
 (\mathcal D-3)^2Q_1&=HQ_1-aH+dT,\\
 \mathcal D^2 z&=Hz,\qquad r^2=(P_1-a)(Q_1-a)+z^2 .
 \end{aligned} \tag{9}
$$

Here $P_1$ has a pole of order two since $Y=iX$. The function $Q_1$ is bounded. Otherwise its leading coefficient at negative order $j$ would be killed by $(j+3i\partial_t-3)^2-1$. For $j<0$ this is impossible. A nonzero algebraic function of $t$ cannot satisfy a first-order constant-coefficient equation with a nonzero exponential rate, by its Puiseux expansion at infinity. Factoring the operator proves it is injective. The same argument at $j=0$ gives the unique coefficient $q_0=-a/8$. Put $K_0=q_0-a=-9a/8$. The last formula in (9) now forces $z$ to have pole order one. Write
$$
 \begin{aligned}
 P_1&=p_0 u^{-2}(1+p),\qquad Q_1=q_0+K_0 q_*,\\
 z&=z_0 u^{-1}(1+v_*),\qquad z_0^2=-K_0p_0,\qquad H=1+V .
 \end{aligned}
$$
The four functions $p,q_*,v_*,V$ have positive orders or vanish. Use $p_j,q_j,v_j,V_j$ for their coefficients at $u^j$, $j>0$. Since $s^2\sim d p_0 u^{-2}$, put $s^{-1}\sim c u$ where $c^2 d p_0=1$, and $T\sim T_3 u^3$ with $T_3=9\beta c^3\ne0$.

For every $0<j<2$ the four coefficients are zero. To check this induct on the common lattice of Puiseux orders. Write $L_j=j+3i\partial_t$ on the coefficient field. The first three equations give
$$
 L_j(L_j+2)p_j=V_j,\quad (L_j-2)(L_j-4)q_j=V_j,\quad L_j(L_j-2)v_j=V_j .
$$
The last equation at order $j-2$ gives $p_j+q_j-2v_j=0$. For an indeterminate $X$, the numerator after cancelling the common factors is particularly simple. One has
$
 (X-2)(X-4)+X(X+2)-2(X+2)(X-4)=24 .
$
The full determinant for the four unknowns $p_j,q_j,v_j,V_j$, replacing $L_j$ by $X$, is up to sign $24X(X-2)$. For $0<j<2$ or $2<j\le3$, the operator $24L_j(L_j-2)$ is injective on algebraic functions by the same exponential-rate test. The adjugate identity then gives uniqueness, which is all that is needed. In particular no term of order $-1$ occurs in $P_1$. At $j=2$ there may be free coefficients. At orders $2<j<3$ the same homogeneous calculation applies. Products of positive-order corrections start at order four. The series $r^2$ has no terms at orders strictly between zero and two because $H-T=9\alpha/r^3$ has none and $r$ is a unit.

At $j=3$ the data on the right side are constant. The operator test gives uniqueness and a constant solution can be found from the nonsingular scalar system at $L_j=3$. Thus we obtain
$$
 15p_3=V_3,\qquad -q_3=V_3+dT_3/K_0,\qquad
 3v_3=V_3,\qquad p_3+q_3-2v_3=0.
$$
Indeed the correction $-aH+dT$ in the equation for $P_1$ has no term at absolute order one. In the $Q_1$ equation the forcing $dT$ enters at absolute order three. The right side $r^2$ of the length constraint has no term at absolute order one. Solving gives $V_3=-5dT_3/(8K_0)$ and $p_3=-dT_3/(24K_0)$.

Finally write the measured potential as
$$
 F=\frac{a}{2}(P_1+Q_1)+\frac{r^2-a^2}{2}+\frac{\alpha}{r}+\frac{\beta}{s}.
$$
The coefficient of $u^{-1}$ is zero while that of $u$ is
$$
        \frac{a p_0 p_3}{2}+\beta c
           =\left(1-\frac{9a}{48K_0}\right)\beta c
           =\frac76\,\beta c \ne0 .
$$
These are the coefficients at the opposite frequencies $1/3,-1/3$ of the original finite sum. Indeed $u=e^{2it/3}/e^{it}$ belongs to the base field and the embedding fixes $\mathbb C(t,u)$. Choosing a root of unity for a finer lattice does not change either coefficient. They must be complex conjugates. This contradiction excludes the last possible vertex and proves the theorem.

## Scope

The massless particle exerts no force on the two primaries. The observed function in this theorem uses a spherical quadratic term. In particular the result does not establish the ordinary spatial Jacobi-potential version by replacing $|q|^2$ with $x^2+y^2$. It does not imply that the positive-mass spatial problem reduces to restricted systems. The [arithmetic check](check_restricted.py) verifies the singular coefficients and the final obstruction in the displayed equations.
