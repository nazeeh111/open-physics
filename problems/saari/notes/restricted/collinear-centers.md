# A spatial test particle with any number of collinear rotating centers

**Theorem proposed for review.** Fix $n\ge2$ distinct real numbers $a_i$ and positive masses $m_i$. The centers rotate uniformly about the origin in a common plane, with rotating positions $(a_i,0,0)$ and nonzero angular speed $\omega$. The centers need not satisfy force equations. For a spatial Newtonian test particle on a collision-free open interval, suppose
$$
       F=\omega^2 |q|^2/2+G\sum_{i=1}^n m_i/|q-a_i e_1|
$$
in rotating coordinates is an exponential polynomial of time. Then the particle is stationary in the rotating frame and lies in the primary plane.

The quadratic term includes the vertical coordinate. This generalizes the [two-center calculation](two-centers.md). The key change is to study every possible zero of a length, including one hidden by poles of the coordinates. This avoids any assumption on the relations among the exponents. For a single zero we compare two scalar equations in axes centered at the corresponding primary. The leading terms that could balance the vector equation violate one of the scalar equations.

## 1. Coordinates and the two kinds of zero

Use units $G=\omega=1$, choosing the sense of rotation by orientation. Put
$$
 R=x^2+y^2+z^2,\quad S=y^2+z^2,\quad r_i^2=R-2a_i x+a_i^2,
 \quad A=\sum_i m_i/r_i^3,\quad B=\sum_i m_i a_i/r_i^3,\quad P=(1-A)x+B .
$$
We use the same differential identities as in the two-center calculation. For clarity, with $D$ or prime denoting time differentiation, they are
$$
 \begin{aligned}
 x''&=2y'+P,\qquad y''=-2x'+(1-A)y,\qquad z''=-Az,\\
 F&=R/2+\sum_i m_i/r_i,\quad x'^2+y'^2+z'^2+z^2=2F+C_J,\\
 W&=(zy'-yz')/S,\quad y'=y S'/(2S)+zW,\quad z'=z S'/(2S)-yW,\\
 x'^2&+S'^2/(4S)+S W^2+z^2=2F+C_J,\\
 F''&=Q+3\sum_i m_i r_i'^2/r_i^3+2P y'-2(1-A)y x'+(1-A)(2F+C_J-2z^2),\\
 Q&=P^2+(1-A)^2 S .
 \end{aligned}                                                     \tag{1}
$$
The last identity follows by differentiating $F'=(1-A)R'/2+B x'$ and using the equations of motion, just as for two terms in the sums. The Jacobi constant $C_J$ comes from the scalar product of the velocity with the acceleration. Use the formulas with $S$ in the denominator only where $S$ is nonzero as a function. If $z$ vanishes identically the [planar theorem](restricted-plane.md) applies. Suppose therefore $z\ne0$ as a function.

Start with germs of the real solution and the positive lengths. Their identities will be used in complex fields, with bilinear squares. Use $K=\mathbb C$ for constant $F$, and otherwise the field generated over $\mathbb C$ by $t$ and the exponentials with exponents occurring in $F$, together with $e^{it}$. In the first step we show that every length is algebraic over $K$. In the second step we remove the variables of $K$ one by one.

At both steps we use the elementary fact that a nonconstant function on a complete nonsingular algebraic curve over an algebraically closed field has a zero. At a zero of a length $r=r_i$ where $F$ is bounded, either another length vanishes or $x$ has a pole. Indeed if $x$ is bounded then $R=r^2+2a_i x-a_i^2$ is bounded, so the pole of $m_i/r$ must cancel another such pole. If $x$ has a pole, all other lengths have poles by subtraction of their squares. In either case $S$ will be nonzero as a function.

We first exclude both kinds of zero by local computations. Sections 4 and 5 justify the differentiations and the existence of such a zero if a length varies. The positions and lengths in these computations are elements of Puiseux series fields. Terms of order zero are called units. We use $O(r^j)$ for order at least $j$ when $r$ has order one, and $o(r^j)$ for strictly higher order. All derivatives of $F$ are bounded at the places in question.

## 2. The finite simultaneous zero calculation

At a place where two lengths $r=r_i,s=r_j$ vanish, put
$$
 d=a_j-a_i\ne0,\quad k=m_j/m_i,\quad
 x_*=(a_i+a_j)/2,\quad R_*=a_i a_j,\quad S_*=-d^2/4.
$$
Indeed $x=x_*+(r^2-s^2)/(2d)$ and $R=r^2+2a_i x-a_i^2$. Each other squared distance there is $(a_l-a_i)(a_l-a_j)\ne0$. Use the selected unit germs of these other lengths. At such a place,
$$
 s=\frac{-k r}{1-r E},\qquad
 E=(F-R/2-\sum_{l\ne i,j}m_l/r_l)/m_i
       =E_0+O(r^2).
$$
Here we first expand formally with the coefficients of $F$ held fixed, so $E_0$ is the expression at $x_*,R_*$. The implicit equation for $s/r$ has derivative one in that unknown at $r=0$ when put in the form $s/r+k/(1-rE)=0$. All other lengths are units whose squared values depend affinely on $r^2,s^2$. Thus the expansion exists with regular coefficients and remains valid under variation of $F$. In particular differentiating $s$ gives $s'=s_r r'+O(r^2)$ if $F'$ is bounded. The partial $s_r$ holds $F$ fixed. In the second application below $F$ will vary at the place, and $E_0$ initially denotes a function of $F$, not just its residue.

Expansion of (1) now gives
$$
 \begin{aligned}
 P&=P_0 r^{-3}+O(r^{-2}),\qquad P_0=-d m_i(1+k^{-2})/2,\\
 A&=A_0 r^{-3}+3m_i k^{-2} E_0 r^{-2}+O(r^{-1}),\qquad
                  A_0=m_i(1-k^{-2}),\\
 Q&=d^2 m_i^2 k^{-2}r^{-6}+O(r^{-5}),\\
 T&=\sum_l m_l(\partial_r r_l)^2/r_l^3=-m_i E_0/r^2+O(r^{-1}).
 \end{aligned}                                                   \tag{2}
$$
The other length derivatives at fixed $F$ are $O(r)$ and derivatives with respect to $F$ are $O(r^3)$. If $k=1$ and $E_0$ vanishes identically in the coefficient field, then $s=-r+O(r^4)$, $x=x_*+O(r^5)$ and $A=O(1)$.

We will use the following order rules in both applications. Normalize so $r$ has order one. Write $r'\sim\sigma r^{1-c}$ if $r'\ne0$. When $c>0$ we require that differentiating a coefficient has order cost strictly less than $c$. Thus for a term of nonzero order $b$ with leading coefficient $L$ the first derivative has leading term $b\sigma L r^{b-c}$. Two differentiations give $b(b-c)\sigma^2 L r^{b-2c}+o(r^{b-2c})$, also when the displayed coefficient vanishes. The same rule follows in a different uniformizing parameter by the chain rule. The justification for the order rules is given separately in each application.

### Bounded $y,z$

If $y$ is bounded so is $z$. By the Jacobi identity in (1), $x',S',W,y',z'$ have orders at least $\min(0,2-c)$, and are bounded if $r'$ is zero. The formula for $F''$ and (2) force $c\ge3$. Indeed for $c<3$ the radial velocity term has order at least $\min(-2c,-c,1)$, and the remaining terms apart from $Q$ have order strictly above $-6$. A zero $r'$ is likewise impossible. If the residue of $E_0$ is nonzero, the same comparison forces $c=3$.

For $k\ne1$ the leading nonconstant term of $x$ has order two. Its second derivative has order $2-2c$, strictly lower than either term of $2y'+P$, impossible. With $k=1$ and nonzero residue of $E_0$, the leading term instead has order three and $c=3$, so $x''$ has order strictly above $-3$ instead of the required $-3$.

If $k=1$ and $E_0$ vanishes in the residue, the applications below have either $E_0=0$ identically or $E_0=O(r^c)$. Hence $x=x_*+O(r^5)$ and $A$ is bounded. Now $z''$ and $(y'+2x)'$ are bounded by the equations of motion. Neither $z'$ nor $y'+2x$ can have a pole since differentiation would increase any pole order. Therefore $S'=2yy'+2zz'$ is bounded. But $S=r^2-(x-a_i)^2=S_*+r^2+O(r^5)$, whose derivative has order $2-c<0$. This excludes the case.

### Transverse poles

If $y,z$ have poles of order $b>0$, the two leading coefficients $Y,Z$ satisfy $Y^2+Z^2=0$. In the applications to this case, $D$ does not decrease order if $c\le0$ or $r'=0$. Then $W=(y'-yS'/(2S))/z$ is bounded, contradicting the pole of $z^2$ in the Jacobi identity. Thus $c>0$. From $z''=-Az$ the coefficient $A$ must have a pole of order $2c$, so $c\le3/2$. The horizontal equation gives $b+c=3$ and $2b\sigma Y=P_0$ since $x''=O(r^{2-2c})$. The Jacobi identity uses $W\sim-b\sigma(Y/Z)r^{-c}$ and forces $b=c$ by cancellation with $z^2$.

Consequently $b=c=3/2$, $k\ne1$, and
$$
       Y^2=9 d^2\sigma^2/16,\qquad
       A_0=-(9/2)\sigma^2,\qquad P_0=3\sigma Y .
$$
This contradicts $P_0^2-d^2 A_0^2/4=d^2m_i^2/k^2$. Thus a finite simultaneous zero is impossible whenever the stated order rules hold.

## 3. One zero and a pole of the coordinates

Suppose only $r=r_i$ vanishes. Use $a=a_i$, $m=m_i$, and $X=x-a$. Since $x$ has a pole, every other length has a pole. By the potential relation,
$$
 \begin{aligned}
 R&=r^2+2aX+a^2\sim-2m/r,\qquad a\ne0,\qquad X\sim C/r,\qquad C=-m/a,\\
 r_j^2&=r^2+2(a-a_j)X+(a-a_j)^2\sim 2(a-a_j)C/r\quad(j\ne i),\\
 S&=r^2-X^2\sim-C^2/r^2,\quad A=m/r^3+O(r^{3/2}),\quad
 H=a+B-aA=a+O(r^{3/2}).
 \end{aligned}                                                       \tag{3}
$$
The expansion for $rX$ is regular in $\sqrt r$ at fixed $F$, with the chosen leading signs of the other lengths. Indeed multiply the relation for $F$ by $r$ and use (3) to express $r/r_j$ as $r^{3/2}$ times a unit in $rX,\sqrt r$. The derivative of the resulting equation in $rX$ at the initial value is $a\ne0$. In particular $\partial_F X=O(1)$, $\partial_r X\sim-C/r^2$.

Assume the order rules of Section 2, including that $D$ never lowers order if $r'=0$ or $c\le0$. Since $z''/z=-A$ has a pole, $r'\ne0$ and $c>0$. The horizontal equation becomes
$$
                        X''=2y'+(1-A)X+H .
$$
If $y,z=O(r^{-1})$, the term $2y'$ is of higher order than $X''$ whose leading coefficient is $(1+c)\sigma^2 C$ at order $-1-2c$. Thus $c=3/2$ and $\sigma^2=-2m/5$ by comparison with $-AX$.

Otherwise $y,z$ have a common pole order $b>1$ with respective leading coefficients $Y,Z$ satisfying $Y^2+Z^2=0$. The equation for $z''$ gives $c=3/2$ and $b(b+3/2)\sigma^2=-m$. The other terms in the horizontal equation have order at least $-4$, so $b\le5/2$. If $b<5/2$ we would again have $\sigma^2=-2m/5$, giving $b=1$. Thus the only remaining balance is
$$
   b=5/2,\qquad \sigma^2=-m/10,\qquad
   (5/2)\sigma^2 C=-5\sigma Y-mC,\qquad Y=(3/2)\sigma C .
$$

The following scalar equations distinguish the two balances. Let $h=(X,y,z)$, $J h=(-y,X,0)$ and $\nabla=D+J$. In these coordinates $\nabla^2 h=-Ah+H e_1$. The relative inertial speed squared $T_v=(\nabla h)\cdot(\nabla h)$ satisfies
$$
             (r^2)''=2T_v-2A r^2+2 H X,\qquad
             T_v'=-A(r^2)'+2 H(X'-y).                         \tag{4}
$$
These follow by bilinear differentiation using skew symmetry of $J$. Since $c=3/2$, the first identity gives
$$
       (r^2)''\sim\sigma^2/r,\qquad T_v\sim(\sigma^2/2+2m)/r .
$$
The coefficient of $r^{-5/2}$ in the second identity must therefore obey
$$
       -\sigma(\sigma^2/2+2m)=-2m\sigma-2a(C\sigma+Y_*)=-2aY_* ,
$$
where $Y_*$ is the coefficient at order $-5/2$ in $y$. In the first balance $Y_*=0$ whereas the left side is $-9m\sigma/5$. In the second the right side is $3m\sigma$ whereas the left side is $-39m\sigma/20$. Both are impossible.

## 4. Algebraicity over the observed signal

Suppose some length is transcendental over $K$. Let $L$ be the field generated by $x,R$ and all lengths over $K$. It has transcendence degree exactly one. Indeed the lengths are algebraic over $K(x,R)$, and the potential relation makes $x,R$ algebraically dependent. The product of $F-R/2-\sum_i \pm m_i/r_i$ over all sign choices is rational in $x,R$ over $K$ and is nonzero in independent variables. As $R$ goes to infinity with independent fixed $x$, its leading term is a power of $-R/2$.

Extend $K$ to its algebraic closure inside an algebraic closure of the field of germs. Take a complete nonsingular curve of the resulting one-variable function field and a zero of a nonconstant length $r$. The chosen $r$ is transcendental over $K$. We may expand the functions of $L$ in Puiseux series in $r$ at the place. Every nonzero element of $K$ is a unit. In particular $F$ and all its derivatives are bounded, and in Section 2 the quantity $E_0$ is a unit or identically zero.

The physical velocities need not initially belong to $L$. We first prove that they are algebraic over $L(y)$. The derivations on $K(r)$ given by $\partial_r$ fixing $K$, and by differentiating $K$ with $r$ fixed, extend uniquely to $L$ in characteristic zero. Thus the physical derivative on $L$ is the second derivation plus $r'\partial_r$. All the length derivatives and $x',S'$ are affine in $r'$ over $L$.

The coefficient
$$
                       T=\sum_j m_j(\partial_r r_j)^2/r_j^3
$$
is nonzero in $L$. At a single zero it starts with $m_i/r^3$ since $\partial_r r_j=O(r^{-3/2})$ for $j\ne i$. At a simultaneous zero it is nonzero by (2) unless $E_0=0$ identically. That equality makes $F$ constant, so $K=\mathbb C$. We give an argument that will also work with complex formal series having positive initial lengths.

Regard $F$ as a function of $(x,R)$ on the cover with lengths adjoined. Its Hessian in these two variables satisfies
$$
 d^2F[w,w]=\tfrac34\sum_j m_j(w_R-2a_j w_x)^2/r_j^5 .
$$
It is nonsingular as a matrix in the field, being positive definite at real positive lengths since two distinct centers suffice. For $w=\partial_r(x,R)$ the expression is $3T$. Suppose $T=0$. The gradient cannot vanish identically, since its derivative would then give the nonsingular Hessian times $w$ equal to zero, whereas $\partial_r r=1$. The gradient annihilates $w$ by constancy of $F$ and also $\partial_r w$ by differentiating again. Hence the two vectors are proportional, and the curve lies on a line. Indeed the ratio to a nonzero component of $w$ has derivative zero, and the constants of $\partial_r$ on an algebraic extension of $\mathbb C(r)$ are just $\mathbb C$.

Every squared length on this line is affine in a line parameter. At a place over infinity in that parameter, each varying length has a pole. The identity for $F$ first forces $R$ constant. It then makes the sum of $m_j/r_j$ over the varying lengths a constant, necessarily zero by the same place. This contradicts the positive values on the original real arc. Thus $T\ne0$ in this last case too.

Now $P$ is nonzero by (2) or (3), and $z\ne0$. In (1) the equation for $F''$ solves for $W$ as a polynomial of degree two in $r'$ with leading coefficient $-3T/(2Pz)$. Substituting this into the Jacobi identity gives a quartic in $r'$ with nonzero leading coefficient since $S\ne0$. Also $z^2=S-y^2$. This proves the algebraicity assertion for the velocities.

Extend the series embedding at the chosen place to all these data by Newton–Puiseux. If $y$ is algebraic over $L$, we need only the algebraic closure of $K$ for coefficients. Differentiation is given by the ground field derivative on coefficients and $r'\partial_r$, by uniqueness on algebraic extensions. Thus it has exactly the order properties used above. If $y$ is transcendental we may choose one extra independent coefficient $w$ in the ground field. Take $w=y$ at a simultaneous zero and $w=y/X$ at a single zero. The series derivative then has the extra summand $w'\partial_w$ acting on the coefficients, obtained as before by the chain rule and uniqueness. The partial derivations on the coefficient field are extended to its algebraic closure before applying them termwise.

For a simultaneous zero this choice makes $y,z$ bounded. The estimate forcing $c\ge3$ in Section 2 uses only the undifferentiated identities (1) and the affine expressions for the radial derivatives. It gives $w'=O(r^{2-c})$, so the order cost of coefficient differentiation is at most $c-2<c$.

For a single zero, $y,z=O(r^{-1})$. The expansion after (3) gives $X'=O(1)+O(r^{-2}r')$. There is cancellation in the meridional part of the Jacobi identity,
$$
 x'^2+\frac{S'^2}{4S}
 =\frac{r^2 X'^2-2r r' X X'+r^2 r'^2}{S}
 = O(1)+O(r'^2).
$$
Thus $W=O(1)+O(r r')$. Moreover
$$
 w'=\frac{z}{X}W+w\left(\frac{S'}{2S}-\frac{X'}X\right),\qquad
 \frac{S'}{2S}-\frac{X'}X=\frac{rr'}{S}-\frac{r^2 X'}{SX}.
$$
Hence $w'=O(1)+O(r r')$. Differentiation of coefficients preserves boundedness if $r'=0$ or $c\le0$, and otherwise costs at most $\max(0,c-2)<c$ in order. This establishes the order rules of Section 3.

Both kinds of zero are impossible. The lengths are therefore all algebraic over $K$. For constant $F$ they are constant. For nonconstant $F$, $x,R,S$ are algebraic and $y'=(x''-P)/2$ is algebraic. If $A\ne1$ as a function then $y=(y''+2x')/(1-A)$ is algebraic and so is $z$. If $A=1$ identically, $z''=-z$ gives $z\in K$, and $y^2=S-z^2$ finishes the argument.

## 5. Removing every time variable

Suppose a length is nonconstant. We may assume $F$ is nonconstant by Section 4. Take a $\mathbb Z$-basis of the additive group generated by the exponents of $F$ together with $i$, and write $u_1,\ldots,u_s$ for the exponentials of the basis elements. Then
$$
 K=\mathbb C(t,u_1,\ldots,u_s),\qquad Dt=1,\qquad Du_j=\nu_j u_j
$$
is a rational function field, by linear independence of polynomial multiples of distinct exponentials. The function $F$ is polynomial in $t$ and Laurent polynomial in the $u_j$.

Choose one coordinate $v$ from this list, including $t$, over whose complementary coordinate field the chosen length is transcendental. Such a choice exists. If the length were algebraic over every complementary field, every coordinate partial derivative would kill it by separability. Differentiating its monic minimal polynomial over $K$ would then kill every coefficient by minimality. They would all be complex constants, a contradiction. Let $k$ be the algebraic closure of the complementary field, so $Dk\subseteq k$. All positions and lengths now lie in a finite extension of $k(v)$ by Section 4. Take a zero of the chosen length on the corresponding complete curve.

There are just two possibilities for the time derivative at this place.

* At infinity in $v$ use the parameter $1/v$. Its derivative has positive order. At finite $v_*\in k$ use $h=v-v_*$. If $Dh$ is zero at the place, again it has positive order or vanishes. In both situations $D$ never decreases Puiseux order, since coefficient derivatives are in $k$.
* Otherwise $Dh$ is a unit. Here $v$ is finite and if $v$ is an exponential coordinate, its value cannot be zero. Hence $F$ and all its derivatives are regular in $h$, even before ramification. If $r$ has positive order $l$ in $h$, differentiation of a term of nonzero order lowers its order in $h$ by exactly one. In the notation of Section 2 this means $c=1/l$. If the residue of $E_0$ vanishes then $E_0=O(h)=O(r^c)$. All local calculations in Sections 2 and 3 therefore apply without any velocity extension. They exclude the zero.

In the first situation $F$ might have a pole. But $A=-z''/z$ is bounded. A zero requires a second zero to cancel in $A$. Then $x,R$ are bounded, $S$ is a unit, and only the two indicated lengths vanish. They must have the same order $l>0$. The function $B$ has pole order $3l$ since the two centers differ. The first equation of (1) makes $y'$ have pole order $3l$, hence $y,z$ have poles of the same order at least $3l$. By $W=(y'-yS'/(2S))/z$ the function $W$ is bounded. In the Jacobi identity $z^2$ now has a pole of order at least $6l$ while $F$ has pole order at most $l$. This too is impossible.

Consequently all lengths are constant. Then $x,R,S$ and $A>0$ are constant. The first equation makes $y$ affine, and $z''=-Az$. Differentiating $y^2+z^2=S$ three times gives $-8Azz'=0$, hence $z=0$ and $y$ is constant. This proves the theorem.

## 6. Formal series with positive initial lengths

We record the complex variant used in the [mass hierarchy argument](hierarchy.md). Let $\Gamma\subset\mathbb C$ be a finitely generated additive group containing $i$, and $\ell:\Gamma\to\mathbb Q$ additive. Take series with terms $u^j p(t)e^{\lambda t}$ having $j=\ell(\lambda)$ a nonnegative integer, $\lambda\in\Gamma$, polynomial $p$, a finite sum at each $j$, and constant order-zero coefficients. Differentiate with $Du=0$. Suppose the initial position is a real stationary test point with positive lengths, the restricted equations hold formally and $F$ is a finite sum of these terms. Then the position series is constant.

Here the $D$-constants in the designated series are just complex constants, since positive powers have no zero frequency. Use the ground field generated by $t$ and the scaled exponentials $u^{\ell(\lambda)}e^{\lambda t}$ for the exponents of $F$ and $i$, allowing rational powers in an ambient field. The rational function description and the derivative on this field are unchanged, again by independence of distinct polynomial exponentials. In Section 4 the Hessian is nonsingular and the sum over varying lengths cannot vanish at the initial data. When $A=1$, the only possible terms of $z$ have frequencies $\pm i$ with constant coefficients, by the coefficient equations. Thus $z$ belongs to the scaled ground field. No conjugation of higher coefficients is needed. The conclusion for constant lengths follows from the three differentiations above.

For the planar exception, use the formal planar argument in Section 3 of the mass hierarchy proof. Its two circular coordinates can have a vanishing product of velocity components even in a nonconstant complex series. A constant circular coordinate would then force constant $F$ and a constant second coordinate, since the potential with one coordinate fixed has isolated reciprocal square-root singularities in the other coordinate. When the product does not vanish the algebraic and pole arguments of the planar proof apply without a reality assumption. This completes the formal variant.
