# A dimension bound for spatial Newtonian constant-inertia orbits

This argument adapts the idea of rescaling a two-edge complex collision from [Mitra and Cao, lines 2874–3006](https://github.com/am610/SAARI/blob/21839197f0655d19de8b1946da9b9667c884da37/manuscript/main.tex#L2874-L3006). Their argument uses planar circular coordinates. The proof below uses scalar third derivatives, includes a separate test for fast transverse motion, and works in three spatial dimensions.

## Result

Let $n\ge4$ and take arbitrary positive masses. For any real collision-free Newtonian solution in three dimensions with constant barycentric inertia on a nonempty open time interval, its mutual squared distances have complex Zariski closure of dimension at most
$$
                         3n-9.
$$
Equivalently, at most $3n-9$ squared distances are algebraically independent over the complex constants. For four bodies at most three can be algebraically independent. The same dimension bound holds for the lengths because adjoining square roots is finite.

For a spatial four-body orbit, inertia and potential alone leave a four-dimensional family. The result removes the case of an orbit algebraically dense in such a family. It leaves the possibilities of dimensions one, two and three.

We take $G=1$ by measuring time in appropriate units. Use centered positions and velocities. Write $w_{ij}=m_i m_j$, $M=\sum_i m_i$, and
$$
 I=\sum_i m_i q_i^2=M^{-1}\sum_e w_e r_e^2,\qquad
 U=\sum_e w_e/r_e .
$$
Here $e$ ranges over unordered pairs and a square of a vector uses the bilinear extension of the real dot product. Conservation of energy and $I''=4T-2U$, where $T$ is kinetic energy, give fixed positive constants $I,U$. Every time derivative of these identities vanishes on the complex Zariski closure of the signed phase data $q,v,r$, away from $r_e=0$. Indeed the Newton field together with $r_e'=(q_i-q_j)\cdot(v_i-v_j)/r_e$ is rational there. The same is true after applying all complex rotations. No global continuation in complex time is assumed.

## A local obstruction

Consider a finite limiting position $q_*$ at which just $r_{12},r_{13}$ vanish. Write $u_*=q_{2,*}-q_{1,*}$, $v_*=q_{3,*}-q_{1,*}$. These are null vectors with $c_*=u_*\cdot v_*=-r_{23,*}^2/2\ne0$. Assume the positions span three dimensions. Edges other than 12 and 13 will be called the remaining edges.

Use the following conditions on the limiting data. For each nonempty subset $J$ of the remaining edges let
$$
        A_J=\sum_{e\in J}w_e r_{e,*}^2,\qquad
        B_J=\sum_{e\in J}w_e/r_{e,*}.
$$
Assume

1. Every $A_J$ and $B_J$ is nonzero, and the sum of all remaining reciprocals with their weights differs from $U$.
2. For every three pairwise disjoint nonempty subsets, $A_J^2\ne4A_K A_L$.

We prove that a complex phase family on which the above identities hold cannot approach these data along a Puiseux arc. Initial velocities may have arbitrary poles. Later we verify the conditions at generic points of this boundary, for every choice of positive masses.

### Rescaling and exact scalar identities

Take $z=r_{12}(0)$ as parameter on the initial arc, allowing fractional powers after finite base change. At nearby formal time write $u=q_2-q_1, v=q_3-q_1$ and set
$$
 \rho=m_3/m_2,\quad \kappa=m_2/\rho^2,\quad
 a=m_1+m_2,\quad b=(m_1+m_3)/\rho^3,\quad
 W=(U-\sum_{e\ne12,13}w_e/r_e)/(m_1m_2).
$$
The potential identity fixes the relative sign and gives the exact expressions
$$
 r_{13}=\frac{-\rho r_{12}}{1-W r_{12}},\quad
 P=u^2/z^2,\quad Q=v^2/(\rho^2z^2)=\frac{P}{(1-zW\sqrt P)^2}.
$$
Use the root with $\sqrt{P(0)}=1$. Write $f=P^{-3/2}$ and $g=f(1-zW\sqrt P)^3$. In particular $g=Q^{-3/2}$ for the indicated branch of $\sqrt Q$.

Use $t=z^{3/2}h\tau, h=z^\alpha$. Choose the least rational $\alpha\ge0$ making every initial $q_i',P',P''$ bounded, with primes denoting differentiation in $\tau$. Such an exponent exists since the initial jets are Puiseux series, and increasing $\alpha$ multiplies first and second jets by the corresponding first and second powers of the additional time factor. If $\alpha>0$, at least one of these initial jets has a nonzero limit. Put
$$
 H=h^2,\quad D=z^2/H,\quad E=zD,\quad
 C=u\cdot v,\qquad K=u'\cdot v-u\cdot v'.
$$
The exact relative equations are
$$
 u''=H(-af u+\kappa g v+z^3 R),\qquad
 v''=H(bg v-m_2 f u+z^3 S).
$$
Here $R,S$ depend analytically on the positions and the nonvanishing signed roots. The full equations for every $q_i''$ also have the factor $H$, with analytic functions of $q,P,z$ near the limiting initial data. Direct differentiation gives
$$
 K'=H[-(af+bg)C+\kappa g v^2+m_2 f u^2+z^3(R\cdot v-u\cdot S)] .
 \tag{1}
$$
Using $(u^2)'''=2u\cdot u'''+6u'\cdot u''$ gives
$$
 \begin{split}
 D P'''&=2\kappa[g'C+g(2C'+K)]-2az^2(f'P+2fP')+z^3R_1,\\
 D Q'''&=-2\kappa[f'C+f(2C'-K)]+2bz^2(g'Q+2gQ')+z^3S_1 .
 \end{split}                                                     \tag{2}
$$
Here $R_1=2u\cdot R'+6u'\cdot R$ and $S_1=(2v\cdot S'+6v'\cdot S)/\rho^2$. With $Z=(Q-P)/z$ the difference and sum read
$$
 \begin{split}
 -E Z'''&=2\kappa[(g+f)'C+2(g+f)C'+(g-f)K]+O(z^2),\\
 D(2P+zZ)'''&=2\kappa[(g-f)'C+2(g-f)C'+(g+f)K]+O(z^2).
 \end{split}                                                      \tag{3}
$$
Two expansions we will use are $Z=2WP^{3/2}+O(z)$ and $g-f=-3zW/P+O(z^2)$.

### Why all rescaled time derivatives are bounded

Use formal power series in $\tau$ with coefficients in the common Puiseux field of the initial data and the chosen rescaling. We show each coefficient of $q,P$ has nonnegative order in $z$. This allows reduction and extraction of Puiseux coefficients throughout (1)–(3). No estimate on a common convergence interval in $\tau$ is required.

If $D^{-1}$ is bounded, (2) for $P$ along with the equations for $q$ gives an analytic recursion from $q,q',P,P',P''$. Otherwise $D\to0$. Denote initial derivatives by a subscript in brackets. Inductively assume $P_{[j]}$ bounded for $j<n$, $n\ge3$. Then $q_{[j]}$ is bounded through $j=n+1$ and $q_{[n+2]}$ is affine in $P_{[n]}$ with bounded coefficients. The first equation of (2) gives $D P_{[n+1]}$ bounded and $D P_{[n+2]}$ affine in $P_{[n]}$ with bounded coefficients.

Differentiate the first equation of (3) $n-1$ times. Its left side is $-zD Z_{[n+2]}$. Since $Z$ is analytic in $q,P,z$ and $2n>n+2$, derivatives of $P$ of orders $n,n+1,n+2$ occur only linearly with bounded lower-order coefficients. Thus the left side is affine in $P_{[n]}$ with coefficients of order at least one. On the right, the coefficient of $P_{[n]}$ tends to $2\kappa c_*(g_P+f_P)|_{z=0,P=1}=-6\kappa c_*\ne0$. All other terms are bounded, including those from the errors displayed in (2). This solves for a bounded $P_{[n]}$, completing the induction. From now on a subscript zero means the reduction modulo positive powers of $z$, as a formal series in $\tau$.

### Leading motion and the case of bounded velocities at the original scale

If $\alpha=0$, the second equation of (3) gives $K_0=0$, whereas (1) gives $K_0'(0)=-(a+b)c_*\ne0$. Thus $\alpha>0$. In that case the leading positions $q_{i,0}$ follow affine lines, and $u_0^2=v_0^2=0$ identically. In three dimensions an affine line on the null cone through a nonzero point is contained in the span of that point. Indeed the point and direction are null and mutually orthogonal, and a totally isotropic subspace has dimension at most one. Consequently
$$
 u_0=A u_*,\quad v_0=B v_*,\quad C_0=c_* AB,\quad
 K_0=c_*(A'B-AB'),
$$
where $A,B$ are affine with $A(0)=B(0)=1$.

We record two facts about these lines.

* $W_0$ is algebraic over $\mathbb C(\tau)$, in an extension generated by square roots of polynomials of degree at most two. If $W_0$ is polynomial then it is constant, by taking a branch to infinity. Every term with a nonconstant squared distance tends to zero there. Comparing with the value at zero would give $B_J=0$ on the set of varying edges if it were nonempty.
* If all squared distances on the lines are constant, then all the leading velocities vanish. The centered direction vectors have pairwise zero dot products by the quadratic coefficients of the distances and centering. Thus they are zero or all multiples of a single null vector. In the latter case the linear coefficients force the position differences between distinct velocity groups to be orthogonal to that vector. Those differences span all position differences by subtraction through a third index from a different group. Full span rules this out. If all velocities coincide then centering gives zero directly.

Thus if $P_0=1$, a polynomial $W_0$ contradicts the normalization of $\alpha$.

### When $E\to0$

The first equation of (3) gives $(f_0 C_0^2)'=0$. Hence
$$
                     P_0=(AB)^{4/3},\qquad f_0=(AB)^{-2}.          \tag{4}
$$
We first prove $P_0=1$ unless the case is already contradictory.

If $D\to\infty$, the second equation of (3) gives $P_0'''=0$. If $D=1$, it gives $P_0'''=2\kappa f_0 K_0$, rational in $\tau$. In either case $P_0$ is rational. Indeed any algebraic function with rational third derivative differs from its normalized field trace by a polynomial of degree at most two. Here this follows by differentiating the trace three times in characteristic zero. By (4) a nonconstant $AB$ of degree at most two cannot give a rational $P_0$. Thus $A=B=1$.

Now suppose $D\to0$. Equation (3) gives $K_0=0$, so $A=B=L$ for an affine $L$. If $0<\alpha<1/2$ then $D,z=o(H)$, so the second equation gives $K=o(H)$. This contradicts $K'/H\to-(a+b)c_* L^{-2}$ from (1). If $1/2<\alpha<1$, then $H,z=o(D)$. Therefore
$$
 (K/D)_0=P_0'''/(2\kappa f_0),\qquad (K/D)_0'=0 .
$$
For nonconstant $L$, the first expression is a nonzero multiple of $L^{11/3}$, which is impossible.

If $\alpha=1/2$, then $D=H=z$ and $K=O(z)$. Put $K_1=(K/z)_0$. Equations (1) and (3) give
$$
 \begin{split}
 K_1'&=-(a+b)c_* L^{-2},\\
 K_1&=\frac{(L^{8/3})'''}{2\kappa L^{-4}}
       +\frac{3c_*}{2}
           \left(L^{10/3}W_0'+\frac43L'L^{7/3}W_0\right).
 \end{split}                                                     \tag{5}
$$
The first line makes $K_1$ rational by direct integration. For nonconstant $L$, the second line has a nonzero term in the $L^{2/3}$ component over the field of remaining square roots. Its other terms belong to the $L^{1/3}$ component. These components and the base field are linearly independent since a degree-three radical of a nonconstant linear polynomial cannot belong to an extension of degree a power of two. If $L=1$, (5) requires $W_0''$ to be a nonzero constant, which the behavior at infinity forbids.

It remains to rule out $P_0=1$, $A=B=1$, $\alpha>1/2$, $E\to0$. Put
$$
 d=2-2\alpha,\qquad b_0=1+d>0,\qquad j_*=\min(1,b_0).
$$
Here $D=z^d, E=z^{b_0}$. Write $P_j$ for the coefficient of $z^j$ in $P$. All exponents lie in one discrete fractional lattice. Every $P_j$ for $0\le j<j_*$ is a polynomial in $\tau$. Indeed $q$ through order $j_*$ is affine at each order since $H=o(z)$. Its products $C,K$ therefore have polynomial coefficients through that order. In the first equation of (3), for $0<j<j_*$ the only dependence on $P_j$ is $-6\kappa c_*P_j'$, and the lower-order coefficients are polynomial by induction. At order $j_*$ the same equation gives, modulo polynomials in $\tau$,
$$
 P_{j_*}\equiv
   \mathbf 1_{b_0=j_*}\frac{W_0''}{3\kappa c_*}
        -\mathbf 1_{1=j_*} W_0 .                                 \tag{6}
$$
This follows by retaining $-2W_0'''$ on the left when $b_0=j_*$, and $-6\kappa c_* W_0'$ on the right when $1=j_*$.

Apply the second equation of (3).

* For $d>0$, the left coefficient at order one is polynomial since it involves only $P_{1-d}$ when that index is nonnegative. On the right the only potentially nonpolynomial term is $-6\kappa c_*W_0'$. In the product $(g+f)K$, use $K_0=0$. Thus $W_0$ is polynomial.
* For $d<0$, compare order $d+j_*<j_*<1$. The left coefficient is $2P_{j_*}'''$ and the right coefficient is polynomial, or zero for a negative order. Equation (6) gives a polynomial $W_0^{(5)}$.
* For $d=0$, compare order one and apply (6). This gives
$$
             \frac{2}{3\kappa c_*}W_0^{(5)}+6\kappa c_*W_0'
                      \equiv0 \pmod{\mathbb C[\tau]}.
$$
Any solution germ extends to an entire function by the constant-coefficient linear equation. Here its algebraic expression by reciprocal square roots stays bounded outside a large disk on every branch, so the entire function is constant.

In each case $W_0$ is polynomial. The two facts about the leading lines now give the contradiction.

### When $E=1$ or $E\to\infty$

Here $D\to\infty$, so $p=P_0$ is polynomial of degree at most two, with $p(0)=1$. The first equation in (3) gives
$$
 -(W_0p^{3/2})'''=
 \begin{cases}
  2\kappa[(p^{-3/2})'C_0+2p^{-3/2}C_0'],& E=1,\\
  0,&E\to\infty .
 \end{cases}                                                      \tag{7}
$$
The operator $F\mapsto (Fp^{3/2})'''/p^{3/2}$ has rational coefficients with possible finite poles only at zeros of $p$. Its value on $W_0$ is rational by (7).

Write $s_e(\tau)=(q_{i,0}-q_{j,0})^2$ for each remaining edge. These polynomials have degree at most two, are nonzero at zero, and give the reciprocal square roots occurring in $W_0$. Collect terms by square class in $\mathbb C(\tau)^*/\mathbb C(\tau)^{*2}$. Distinct classes are linearly independent over the rational functions in the multiquadratic extension, and differentiation preserves each class. Two nonsquare polynomials of degree at most two of the same class are proportional, as their simple roots agree. Their combined reciprocal contribution is nonzero by the condition on $B_J$.

For any nonsquare $s_e$, rationality in (7) thus implies $(p^{3/2}/\sqrt{s_e})'''=0$, so $p$ has the same square class as $s_e$. Consequently $s_e$ is proportional to $p$. A nonconstant square $s_e$ is the square of an affine polynomial times a constant. All terms with its same root give an uncancelled simple pole in the rational part of $W_0$ by the same $B_J$ condition. If this root is not a root of $p$, the third-order operator gives a pole of order four there, impossible in (7).

These alternatives imply all $s_e$ are constant. Here are the details. The inertia identity gives $\sum_e w_e s_e=MI$, where the two zero edges contribute zero. If $p$ is constant there are no allowed nonconstant $s_e$. If $p$ is linear the only possible varying groups have normalized polynomials $p,p^2$, and their weighted coefficients must both vanish. If $p$ is a quadratic with a repeated root, only a single varying group is possible, again with zero coefficient. These violate the conditions on $A_J$ for any nonempty group.

If $p=L_1L_2$ with distinct affine factors normalized to one at zero, the varying groups have normalized polynomials $L_1L_2,L_1^2,L_2^2$. Their weighted sum must be constant. The two linearly independent affine polynomials $L_1,L_2$ express the constant one as a linear combination with both coefficients nonzero. Thus a nonzero constant expressed as a quadratic form in them has all three coefficients nonzero and the mixed coefficient squared equals four times the product of the other two. The three coefficients of the weighted sum are $A_J,A_K,A_L$ on disjoint sets, forbidden by hypothesis. A zero constant requires all three coefficients zero by linear independence, also impossible for any nonempty group.

The leading lines are therefore constant. In particular $C_0=c_*$ and $W_0$ is a nonzero constant. If $E\to\infty$, (7) forces $p^{3/2}$ polynomial of degree at most two, so $p=1$. If $E=1$ and $p\ne1$, cancel the nonzero polynomial $p'$ in (7) to obtain
$$
                    W_0 p(6pp''-(p')^2)=8\kappa c_*.
$$
A nonconstant polynomial cannot divide this nonzero constant. Again $p=1$, contradicting the choice of $\alpha$. This proves the local obstruction.

## Why the boundary conditions are generic

Take independent relative coordinates $x_i=q_i-q_1$, $2\le i\le n$, imposing only $x_2^2=x_3^2=0$. This variety is a product of two irreducible three-dimensional ambient null cones with the unconstrained coordinates. Generic $x_2,x_3$ have nonzero pairing, and $x_4$ can be chosen outside their plane. We can scale to the required value of inertia whenever the unscaled inertia is nonzero. Since the conditions on squared distances below are homogeneous, it suffices to check them before scaling.

The remaining squared distances are invertible linear combinations of the Gram entries $x_i\cdot x_j$ other than the two zero diagonal entries. All linear forms in these entries and all homogeneous quadratics remain independent in the sense that no nonzero polynomial of either of those degrees vanishes on the variety. To see this for quadratics, separate the monomials by their multidegrees in the individual vectors. If a null vector occurs twice in a monomial, its diagonal entry is absent, so the two occurrences must pair with the other two slots. This gives a unique, nonzero monomial of that multidegree. If each null vector occurs at most once, multilinearity and the fact that the null cone spans $\mathbb C^3$ extend an identity to unrestricted vectors. For unrestricted vectors there is no quadratic identity in Gram entries. Polarize any candidate quadratic on symmetric matrices and evaluate on sums $aa^\mathsf T+bb^\mathsf T$, which are Gram matrices of vectors in two dimensions. Subtract its values on the individual summands. Its polar form vanishes on all pairs of rank-one matrices, which span the symmetric matrices. The same spanning argument and multilinearity prove the linear claim. Thus $A_J\ne0$ and $A_J^2\ne4A_K A_L$ hold generically. In particular the unscaled inertia is generically nonzero.

For the reciprocal conditions, each remaining edge can be made null separately with all other remaining edges nonzero and the inertia nonzero.

* To make 23 null take $x_3$ a nonzero multiple of $x_2$, then choose $x_4$ and further vectors generically. The coefficient of $x_4^2$ in $MI$ is positive.
* For $j\ge4$, take $x_j=\epsilon y,\ x_2+\epsilon y$ or $x_3+\epsilon y$, respectively, to make $1j,2j$ or $3j$ null. Here $x_2\cdot x_3\ne0$, $y$ is a generic null vector and $\epsilon$ is small and nonzero. The other remaining squares among these four bodies are nonzero. If there are exactly four bodies, the limiting inertia as $\epsilon\to0$ is a positive multiple of the nonzero square of 23. With more bodies the extra positions can be chosen generically.
* To make $jk$ null for $j,k\ge4$, take $x_k=x_j+y$ for generic $x_j$ and nonzero null $y$. The coefficient of $x_j^2$ in $MI$ after this substitution is $(m_j+m_k)(M-m_j-m_k)>0$.

Approach each such point along the two-null-edge variety after scaling to the required inertia. The singled-out reciprocal dominates every bounded sum of the others, for all signs. Hence no specified remaining reciprocal subsum can vanish identically or be a fixed constant on any signed component dominating this variety. Equivalently, taking the product over sign choices gives a nonvanishing rational function on a dense open subset. This proves the asserted genericity simultaneously for the finitely many conditions.

## Reaching the boundary at maximal dimension

Let $k=3(n-1)$ and $m=\binom n2$. In projective centered position, signed length and scale coordinates $[q:r:t]$ consider
$$
   I(q)=I t^2,\qquad r_e^2=(q_i-q_j)^2\quad (e=ij).
$$
This space is finite over the smooth position quadric in $[q:t]$, of dimension $k-1$. The equations are monic in their root variables on each position chart. The cover is irreducible. Indeed, working on $t=1$, each single-edge null locus in the position quadric is irreducible and reduced, with no other squared distance generically zero. For this, use that edge vector and its mass-orthogonal complements as independent coordinates. Its square vanishes on an irreducible quadric cone, with the remaining variables on a nonzero-level nondegenerate quadric. Thus the squared distances are independent modulo squares in the function field by their odd orders on these loci. Successive square roots give a field extension of degree $2^m$, so there is a single component over the generic point. No component can lie over a proper closed subset, since a finite map preserves dimension and the displayed equations give dimension at least $k-1$ for every component. This also shows that the potential cannot be constant on the cover, since it diverges at a generic single-edge zero.

Impose the homogeneous level equation
$$
   t\sum_e w_e\prod_{j\ne e}r_j-U\prod_j r_j=0.                   \tag{8}
$$
Its components have dimension $k-2$. The orbit's signed positions generate an irreducible closure after saturation by complex rotations. Analyticity of the orbit gives irreducibility before saturation by the identity theorem, and the complex rotation group is irreducible. If the positions ever have rank at least two, the generic rotation orbit has dimension three. Indeed no nonzero skew matrix can annihilate two independent vectors in three dimensions. Therefore an orbit with distance dimension $\delta$ gives a signed position closure of dimension at least $\delta+3$. This uses only that rotations preserve distances and so lie inside each generic distance fiber. In the persistently collinear case the centered positions up to rotation are given by $n-1$ scalar coordinates satisfying a single fixed nonzero inertia equation, so $\delta\le n-2\le3n-9$. Otherwise $\delta\le k-5=3n-8$, and equality would make the saturated position closure an entire component $Y$ of (8).

We show that every such component meeting the ordinary collision-free chart reaches a generic adjacent two-edge boundary. Intersect $Y$ with $r_{12}=0$. The intersection is nonempty by projectivity and every component in it has dimension $k-3$. By (8) each lies in a two-root locus $r_{12}=r_f=0$ or a root-at-infinity locus $r_{12}=t=0$. Each such component maps onto the corresponding entire position locus by the finite projection.

Here are the dimension and irreducibility details for that assertion. For two distinct edges use their independent difference vectors as two coordinates in the translation-reduced space, completing by mass-orthogonal coordinates. The two specified vectors range on independent null cones. On the complement the inertia form is nondegenerate in $3(n-3)\ge3$ variables. The inertia equation also includes $-I t^2$, with $I\ne0$. Over the function field of the two cones this equation is irreducible, since its highest part in the complementary variables and $t$ has rank at least four. It is monic up to a constant in one complementary variable, so the coordinate ring injects after localization at the nonzero functions of the cones. This proves irreducibility of the affine cone and hence of its projectivization. The position locus has projective dimension $k-3$. For one root and $t=0$, use one null vector and a complementary nondegenerate zero-level quadric in $3(n-2)$ variables. This too is irreducible of dimension $k-3$. A finite projection from a component of the same dimension onto either irreducible locus is surjective.

If $f$ is adjacent to 12, the local obstruction applies at a generic point. The following connections force this case from both remaining alternatives.

* If $f$ is disjoint, relabel it 34. In the position locus choose a point with 13 also null, $t\ne0$ and all other lengths nonzero. The three edge vectors on the tree 12, 13, 34 are independent coordinates. Choose them as generic nonzero null vectors. The other three squared distances on those bodies are generically nonzero. The relative vector of 34 can first be chosen small, so the inertia before scaling approaches a nonzero multiple of the square of 23 when $n=4$. For $n>4$ the other positions can be generic. Scale to the specified inertia. At this point the three vanishing squared distances have independent differentials on the position quadric, since their gradients on the independent vectors are nonzero and the derivative of the inertia equation in $t$ is nonzero on the affine cone. Thus the signed cover is smooth with $x=r_{12},y=r_{34},z=r_{13}$ among its coordinates. Other signed lengths are analytic units. Dividing by these units as a product, the lowest degree part of (8) is a nonzero multiple of
$$
                        w_{12}yz+w_{34}xz+w_{13}xy .
$$
It has rank three.
* For $r_{12}=t=0$, add $r_{13}=0$. Choose generic nonzero null vectors $x_2,x_3$ with nonzero pairing. In complementary coordinates the inertia equation at $t=0$ fixes a nonzero value of the nondegenerate complementary form, since the inertia of the centered 123 triple is $w_{23}r_{23}^2/(m_1+m_2+m_3)$. Choose a generic point of this complementary quadric. To see explicitly that the other lengths can be nonzero, initially put all remaining bodies at one common point. Its displacement from the triple center has a prescribed nonzero square. Each distance to a member of the triple vanishes only on a proper hyperplane of that quadric, because none of the three positions is the triple center. Split the additional bodies by small distinct generic displacements of weighted mean zero, adjusting the common displacement by a scalar to preserve the inertia equation. Their mutual squares can thus all be nonzero. At the resulting point $t,r_{12}^2,r_{13}^2$ are independent local coordinates among others downstairs, by the nonzero complementary gradient. Upstairs use $t,x=r_{12},y=r_{13}$. The lowest degree part of (8) after dividing by the product of nonzero lengths is
$$
                        w_{12}ty+w_{13}tx-Uxy ,
$$
again of rank three.

In either connection, surjectivity supplies a lift on $Y$. A rank-three quadratic form cannot be a product of two linear forms, so the hypersurface germ there is irreducible by taking lowest homogeneous terms of any putative factorization. It has a unique local component. The germ of the adjacent two-root locus $r_{12}=r_{13}=0$ lies in that hypersurface. Consequently it lies in $Y$, and has dimension $k-3$. As above, its component projects onto the entire adjacent position locus. This proves reachability at generic boundary data, including the required sign-independent conditions.

Finally the saturated phase closure projects dominantly to $Y$. Compactify only its velocity fibers by projective space, taking the closure of the graph, so the projection is proper. Above a boundary point from the preceding paragraph choose a point of this graph closure and an algebraic curve through it with generic point in the ordinary phase chart. Such a curve is obtained by successive general sections through the point, keeping a branch outside the proper closed complement. Normalization gives a Puiseux arc in which positions are finite and velocities meromorphic. Write the initial value $z=r_{12}=\eta^e u(\eta)$ in a local parameter $\eta$ with $e>0$ and a unit $u$. Then $s=\eta u(\eta)^{1/e}$ is a local parameter and $z=s^e$. Meromorphic functions in $s$ admit Puiseux expansions in $z$. The identities used in the local argument hold at the generic point of the arc. That argument gives a contradiction.

Thus the maximal dimension $3n-8$ is excluded, proving the claimed bound. The argument covers isolated rank loss without choosing a moving body frame. All time derivatives were used as identities on the phase closure. This proof does not supply a numerical cutoff on their order or a formal verification of the global theorem.
