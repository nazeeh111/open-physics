# Two leading masses and a strictly ordered hierarchy

**Theorem proposed for review.** Fix $N\ge3$, $A<\infty$ and $B<\infty$. Order the positive masses as $m_1\ge m_2\ge\cdots\ge m_N$. There exists $\delta>0$, depending only on $N,A,B$, with the following consequence for the spatial Newtonian problem:
$$
 \frac{m_1}{m_2}\le B,\qquad
 \max_{2\le j<N}\frac{m_{j+1}}{m_j}<\delta,\qquad
 \frac{\max_{i<j}r_{ij}}{\min_{i<j}r_{ij}}\le A
        \quad\text{at one instant}.
$$
If the scalar inertia about the center of mass is constant on a collision-free interval of positive duration containing that instant, the motion is a relative equilibrium. For $N\ge8$ **no** constant-inertia motion satisfies the three bounds once $\delta$ is sufficiently small.

The limiting ratio of the two largest masses may be one. The [single-primary argument](one-dominant.md) will remove the upper bound on that ratio. The proof permits any relative orders of the later ratios as they tend to zero. It uses no prescribed symmetry, planarity, condition on initial velocities or nonresonance hypothesis. It gives no numerical threshold. The last bound need only hold at one time, but its presence matters. The argument below does not cover collapse of mutual length scales along with the mass ratios.

## 1. Selecting a sequence by an analytic arc

Assume the claimed implication fails for arbitrarily small ratios. For each such motion choose the given instant as time zero and normalize $G$ and total mass to one and the shortest distance at that instant to one. The [relative speed estimate](../rate.md) bounds all initial relative velocities by $A C_N$, even for very small masses. Use barycentric initial positions and velocities. All initial data are bounded. Pass to a limit with distinct positions, two strictly positive masses and all later masses zero.

We may work along a real analytic arc of such data parameterized by $u>0$ near zero with analytic extension to zero. Indeed the constant-inertia condition is a finite system of polynomial equations on adding reciprocal lengths, by the [polynomial derivative criterion](../detector.md). Alternatively the Noetherian argument in the rate estimate applies directly. The denominators of the ratios are nonzero along the sequence. Include the ratios as coordinates, clearing denominators and imposing positivity before real semialgebraic curve selection. In the rigidity assertion select counterexamples by the strict inequality $I K-|L|^2>0$ at zero, with $K$ twice kinetic energy and $L$ angular momentum. Indeed, writing $\omega=L/I$ in the centered inertial frame gives
$
 IK-|L|^2=I\sum_i m_i\big(|\dot q_i-\omega\times q_i|^2+(\omega\cdot q_i)^2\big).
$
Since the left side is constant, its vanishing at one instant forces uniform rotation throughout. Conversely, in a relative equilibrium the force equations on the rotation axis imply all axial positions agree, by summing their mass-weighted products with the axial accelerations. They then vanish by centering, giving equality. For the nonexistence assertion select all such motions without this inequality. A regular endpoint of an interval is harmless by the local analytic extension of Newton's equations.

Write $d_j$ for the vanishing order of mass $m_j$ in $u$. Then
$$
                      0=d_1=d_2<d_3<\cdots<d_N.
$$
The limiting motion is obtained by analytic dependence of the solution on initial conditions and parameters on a common small time interval. The relative separation of the two surviving masses is constant since their moment of inertia is. The limiting binary is therefore circular by its central force equation, with nonzero angular momentum.

For each small $u$ rotate the axes so the actual constant angular momentum is vertical, and change length and time units so that $|L|/I=1$, retaining $G=M=1$. These choices can be made analytically because the limiting angular momentum is nonzero. For example use the time unit $I/|L|$, the length unit $(I/|L|)^{2/3}$ in the previous units, and a fixed auxiliary vector projected perpendicular to the angular momentum to choose the first horizontal direction. Fix the orientation of the horizontal plane so the limiting binary lies on its first axis at time zero. In a frame rotating about the vertical at speed one, write the centered positions as $x_i$, their heights as $z_i$ and $J(x,y,z)=(-y,x,0)$. The limiting binary is at rest a unit distance apart. The equations and constants are
$$
 \begin{aligned}
 (D+J)^2 x_i &= \sum_{j\ne i} m_j \frac{x_j-x_i}{|x_j-x_i|^3},\quad D=d/dt,\\
 \mathcal E&=\sum_i m_i\big(|D x_i|^2+z_i^2\big)=K-2L_z+I,\\
 \sum_i m_i\langle Jx_i,Dx_i\rangle&=\sum_i m_i z_i^2 .
 \end{aligned} \tag{1}
$$
The scalar $\mathcal E$ is constant in time. The last equality follows from $L_z=I$ and is used at the end. All displayed identities hold coefficientwise along the arc. Squared norms in complex coefficient calculations will be extended bilinearly.

## 2. Each limiting light body must be stationary

This step uses the [spatial restricted theorem](two-centers.md). We give the induction because even the response of an arbitrarily small mass can affect the inertia.

Suppose all limiting positions for labels below $j$ are stationary in the rotating frame and have height zero. This is true for $j=3$. Through every order strictly below $d_j$, the solution coefficients of these earlier labels are exponential polynomials in time. Indeed all forces from labels at least $j$ are absent at those orders. The earlier positions and distances have constant limiting values. At every new order the equations are linear constant-coefficient equations with forcing polynomial in earlier orders and constant parameter coefficients. Solving such an equation with exponential-polynomial forcing gives an exponential polynomial, including at repeated or resonant roots.

Take the coefficient of order $d_j$ in $\mathcal E$ in (1). Each earlier label contributes an exponential polynomial because both $D x_i$ and $z_i$ have zero constant term in $u$. Their squares cannot use a solution coefficient of order $d_j$. Every later label has mass of higher order. Write $q(t)=x_j(t,0)$. Thus
$$
                           |Dq|^2+q_z^2
$$
is an exponential polynomial on the common interval. But $q$ solves the restricted equation with the two limiting primaries. Its Jacobi identity turns this expression into twice the spherical observable of the restricted theorem plus a constant. Consequently $q$ is stationary and has height zero. This proves the induction.

There are only five possible stationary test locations. The vertical force gives $z=0$. In the notation of (1) of the restricted theorem, either $y=0$ or $A=1$. In the latter case $B=0$ there as well, so both lengths are one, giving the two equilateral positions. On the line the function
$$
 x-\alpha(x-a)/|x-a|^3-\beta(x-b)/|x-b|^3
$$
is strictly increasing on each complementary interval of $a,b$, going from negative to positive by its endpoint limits. This gives exactly three roots. No limiting light body can coincide with another, by the fixed initial separation bound. Thus $N\le7$, proving the nonexistence assertion.

## 3. A complex version needed for the perturbation

The next argument analyzes an infinite collection of the time harmonics of the arc simultaneously. The leading harmonic series can be complex and need not represent a real trajectory. Here is the precise variant of the restricted theorem we need.

Let $\Gamma\subset\mathbb C$ be a finitely generated additive group containing $i$ and let $\ell:\Gamma\to\mathbb Q$ be additive. Take formal series whose terms are
$$
                 u^n p(t)e^{\lambda t},\qquad n=\ell(\lambda)\ge0,\quad
                 n\in\mathbb Z,\quad\lambda\in\Gamma ,
$$
with finitely many terms at each $n$ and a constant, independent of $t$, at $n=0$. Here $p$ is a complex polynomial. Keep the time derivation $D$ with $Du=0$. These series form a domain in the formal series field over meromorphic germs of time. Its only $D$-constants are the complex constants. Indeed the coefficient of a positive power of $u$ has no exponent zero and cannot be a nonzero constant. We use analytic expansions at fixed real collision-free data for any square roots.

**One-sided assertion.** Suppose a triple of these series solves the restricted equations of a fixed circular binary, starts at order zero at a real stationary test position and has $|Dq|^2+q_z^2$ a **finite sum** of such terms. Then the triple is constant.

To prove this, its Jacobi identity holds by formal differentiation and the preceding constants argument. Its spherical observable $F$ is therefore a finite sum, with a constant term and only exponents of positive $\ell$ beyond that. Embed the exponential ground field of the restricted proof on the subgroup generated by the finitely many exponents of $F$ and $i$ by sending $e^{\lambda t}$ to $u^{\ell(\lambda)}e^{\lambda t}$, allowing rational powers of $u$ in the ambient field. This is an injective differential map fixing $\mathbb C(t)$, by linear independence of polynomial multiples of distinct exponentials on grouping by powers of $u$. The field operations in the restricted argument apply in this image, independently of the original formal valuation.

For the planar case the only change to [the planar proof](restricted-plane.md) is the possibility that a complex isotropic velocity has $pq=0$ identically, with $p,q$ denoting the two circular velocity components there. The Jacobi identity then makes $F$ constant. One circular coordinate is constant by the constants argument. With it fixed at its real-data value, distinct from the corresponding coordinates of the primary points, the potential cannot be constant in a varying second coordinate. Indeed the corresponding algebraic function of that coordinate has an isolated reciprocal square-root singularity at the coordinate of each primary. Equivalently continue the one-variable germ to such a point while avoiding the other branch points. A nonconstant formal coordinate is transcendental over the algebraically closed field $\mathbb C$, so cannot annul a nonzero algebraic function over it. For $pq\ne0$ the finite determination lemma and pole argument apply without any conjugation hypothesis.

For the nonplanar case the simultaneous-zero argument only requires $F+\alpha\beta/2\ne0$, true already at order zero. If $F$ is constant the two distances and $x$ are constant. From $y''=0$, constant $S$ and $z''=-Az$ with $A>0$ constant we again get constant $y$ and $z=0$. For example differentiating $y^2+z^2$ three times gives $-8Azz'=0$. If $A=1$ identically in the nonconstant case, the ground field already contains both scaled exponentials of rates $\pm i$. Solutions to $z''=-z$ in the designated series have exactly these exponential rates, by the constant-coefficient equation at every order, so the algebraicity argument still applies.

If $F$ has a nonzero exponent, use the pole analysis of Sections 4–5 of the [spatial restricted proof](two-centers.md). Up to that point the proof uses no reality of the higher coefficients and needs no growth argument for a nonconstant ordinary polynomial, since that case is excluded here. Each nonzero vertex of the support together with the origin is $2i/3$ or $-2i/3$. The positive-$\ell$ condition permits at most one of them. The rank-one expansion in Section 6 then applies at that vertex. For the negative sign, interchange the two circular coordinates and reverse time, which replaces the exponent by its negative and $\ell$ by $-\ell$. The expansion forces a nonzero term at the opposite half-exponent. This is impossible by the positive-$\ell$ condition. This proves the one-sided assertion.

## 4. An extremal collection of harmonics

By Section 2 all limiting data are stationary. Thus for the full system **every** coefficient of the arc is an exponential polynomial, by the same induction on the order in $u$. All exponents belong to the finitely generated additive group $\Gamma$ generated by $i$ and the characteristic roots of the constant linearization at the limiting configuration. This statement includes any polynomial factors in time coming from resonances or zero roots.

Suppose a nonzero exponent occurs. Choose an integer additive functional $b:\Gamma\to\mathbb Z$ positive on at least one occurring exponent. Among terms of position and velocity of positive order $n$, the maximum of $b(\lambda)/n$ is positive and attained. In detail, consider each nonzero characteristic root with positive $b$ that actually occurs, at its first order of occurrence. These finitely many ratios bound all ratios inductively. At a new order a frequency not coming from the forcing must be a characteristic root. In the forcing, the orders and $b$-values add under multiplication, and terms of order zero are constants. Thus any positive ratio must have a characteristic root as an ancestor with at least that ratio. This also proves that the finite set of candidates for the maximum is nonempty.

Divide $b$ by this maximum to obtain a rational additive function $\ell$. Give every term of the solution the nonnegative weight
$$
                               n-\ell(\lambda).
$$
Weights lie in a fixed discrete lattice, are additive under multiplication and are preserved by $D$ on terms which survive differentiation. They are positive for every positive-order coefficient of a scalar parameter. In particular the masses have leading weights $d_i$.

Keep just the terms of weight zero in the equations. This is a legitimate formal operation even though the resulting series may be infinite. At each fixed power of $u$ only finitely many terms of an analytic composition contribute, since one expands about a constant collision-free configuration. Higher weights cannot return to weight zero in products. Write $X_i$ for the weight-zero position lists. At least one of these is nonconstant by attainment of the maximum. The first two solve the unperturbed binary equation, and all the later ones feel just the first two.

### The primary binary cannot carry an extreme harmonic

In the weight-zero identities, only the two heavy masses enter the global sums. The center of mass vanishes, the angular momentum is vertical with magnitude equal to the inertia, and both invariants have their limiting real values. This follows because the series at weight zero have no nonconstant time-independent elements. The relative vector $X=X_2-X_1$ has constant square one and
$$
                 X\times (D+J)X=e_3
$$
by the two-body formulas and the chosen normalization. Dotting with $X$ gives zero height. Also $X\cdot(D+J)X=0$. The vector triple product now gives $(D+J)X=e_3\times X=JX$. This works with the bilinear products of the series. Hence both primary positions are constant.

### The first light label with a nonconstant series

Let $j$ be the least index at which $X_j$ is nonconstant. For every $i<j$ all harmonics of $x_i$ of any fixed weight $w<d_j$ form a finite sum. This is a second induction, now in **weight**, which requires justification because a weight can contain infinitely many different powers of $u$.

At weight zero this is known for $i<j$. For the step, labels at least $j$ have no effect at weights less than $d_j$ because of the multiplying mass and nonnegative weights elsewhere. The other positions have constant weight-zero values. The unknowns at weight $w$ therefore solve a linear constant-coefficient system about those values. Its forcing has only finitely many terms: the lower weights are finite in number by discreteness, the induction gives finitely many harmonics at each, and the number of positive-weight factors in a product is bounded by $w$ divided by the least positive lattice spacing. The background constants have already been absorbed into the derivatives of the analytic force at that background.

For a forcing term of power $n$ and exponent $\lambda$ the solution of the coefficient equation adds at most polynomial factors in $t$ at that exponent. Any additional homogeneous frequency is one of the finitely many characteristic roots. For a fixed $w$ and such a root, the condition $n=w+\ell(\lambda)$ allows at most one power of $u$. This proves finiteness at that weight, irrespective of repeated eigenvalues.

Now take weight $d_j$ of $\mathcal E$ in (1). All earlier terms are finite sums because their velocity and height series start at **positive weight**, and hence their squared terms at weight at most $d_j$ use only weights strictly below $d_j$. The terms from later labels vanish by the strict mass hierarchy. The term of label $j$ is its positive leading mass coefficient times
$$
                    u^{d_j}\big((D X_j)^2+(X_j)_z^2\big).
$$
Since $\mathcal E$ is time-independent, its part of this weight is at most a single constant times $u^{d_j}$. Thus $(D X_j)^2+(X_j)_z^2$ is a finite sum. The one-sided assertion now makes $X_j$ constant, a contradiction. This excludes every nonzero exponent in the original arc.

## 5. Polynomial time dependence gives no motion

It remains to exclude nonconstant polynomial coefficients in physical time. Suppose $n\ge1$ is the first arc order at which some $D x_i$ has a nonzero coefficient. All lower position coefficients are constant. Their heights are zero. To see the latter assertion, at any first nonzero lower height order the vertical equation is the static mass-weighted force equation with just the limiting primaries as sources. At the two primaries it forces equality of heights, hence zero by centering. At each light label the coefficient of its height is the strictly negative sum of the two inverse cubes with their primary mass factors. Thus all heights vanish at that order as well.

Write $V$ for the polynomial coefficient of $D x$ at order $n$. Differentiation of Newton's equation gives a homogeneous constant-coefficient variational system
$$
                     D^2 V+2 J D V=H V ,
$$
where $H$ is the derivative of the rotating static field at the limiting positions, with the limiting masses. The top coefficient $v$ of the nonzero polynomial $V$ satisfies $H v=0$. The coefficient identity for the center gives $\alpha v_1+\beta v_2=0$. By the last equation of (1), since all earlier heights are zero,
$$
             \alpha\langle JX_1,v_1\rangle+
             \beta\langle JX_2,v_2\rangle=0 .
$$

The static derivative on the relative binary coordinate is $\operatorname{diag}(3,0,-1)$ in the radial, transverse and vertical basis. The common vertical translation is removed by the center identity and the horizontal rotation is removed by the last displayed equation. Thus $v_1=v_2=0$.

Every remaining label now sees just the restricted static derivative. Its vertical entry is $-A<0$. At a collinear test point the planar entries are $1+2A,1-A$, both nonzero since $A=1$ would force both primary distances to be one. At an equilateral test point the planar matrix is
$$
      3\alpha(q-ae_1)(q-ae_1)^{\mathsf T}
          +3\beta(q-be_1)(q-be_1)^{\mathsf T}
$$
on the plane. It is positive definite by independence of the two rays. There is therefore no nonzero $v$, contradicting the choice of $n$.

All the Taylor coefficients of the rotating velocity vanish. Real analytic dependence on $u,t$ in a common neighborhood gives stationarity for sufficiently small positive $u$. Stationarity also forces all the heights to vanish by the vertical force equation with positive masses. The motion is a relative equilibrium and remains so by uniqueness. This contradicts the selected counterexample arc and proves the theorem.

## 6. A power-law formulation

With $B$ fixed, put $\epsilon=\max_{2\le j<N}m_{j+1}/m_j$. As $\epsilon\to0$, a nonrigid constant-inertia motion in this regime would require
$$
         \frac{\max r_{ij}}{\min r_{ij}}\ge c\,\epsilon^{-1/D}
$$
at **every** time, for some $c>0$ and positive integer $D$ depending on $N,B$. The same holds for any constant-inertia motion when $N\ge8$. Indeed the attainable pairs of $\epsilon$ and reciprocal distance ratio at one regular instant are semialgebraic by the polynomial criterion and projection. Where nonempty, the supremum of the second variable at each $\epsilon$ is a semialgebraic function. The theorem makes it tend to zero. Its Puiseux expansion gives the asserted power bound, with the result vacuous if the attainable set stays away from zero. No effective exponent is claimed.

### Why this does not settle the general case

With three surviving masses the test particle could see three noncollinear primaries, beyond the present spatial proof. The [collinear array theorem](collinear-centers.md) allows an extension [near several collinear leading masses](several-leading.md). For two later masses entering at the same order, one learns that a **sum** of their observables is an exponential polynomial. It is not yet justified to separate those contributions. The comparison also leaves open a collision in the normalized limiting data.
