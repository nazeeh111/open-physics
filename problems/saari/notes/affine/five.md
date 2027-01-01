# Five spatial bodies with one fixed affine relation

**Theorem for review.** Fix any five positive masses. In the space of real five-point templates spanning three dimensions there is a nonempty Zariski open set with the following property. No collision-free Newtonian motion through such a template, preserving its affine relation, can have constant scalar inertia about the center of mass. The open set can depend on the masses.

A spatial frame consists of four affinely independent points. Preserving the relation means that the fifth keeps its three barycentric coordinates relative to that moving frame. This gives the missing five-body case of the constant-inertia conclusion in [the fixed-template argument](fixed-affine.md). We make no finiteness assertion for the instantaneous force equations on five labels. The time dependence supplies a separate constraint here.

## 1. The one missing direction

Use $G=1$, total mass $M$ and the inner product $\langle x,y\rangle=\sum m_i x_i y_i$ on scalar lists. Work first over the reals and then by bilinear extension. Let $E$ be the four-dimensional space of centered lists. A template has, up to scale, one nonzero affine relation
$$
     \sum_i m_i h_i b_i=0,\qquad h\in E.
$$
Here $b_i$ are the points of the template. Let $W=h^\perp$ in $E$. Choose orthonormal coordinates on $W$. For the directed edge $ij$ put
$$
 d_{ij}=e_i/m_i-e_j/m_j\in E,\qquad
 u_{ij}=\operatorname{proj}_W d_{ij},\qquad
 \Delta h_{ij}=h_i-h_j,\qquad w_{ij}=m_i m_j .
$$
The list $e_i$ is the coordinate vector at label $i$. If the relation persists, all three centered rows of the motion belong to $W$. Their coordinates are the rows of a three-by-three matrix $X$ with $q_i-q_j=Xu_{ij}$. At the initial instant $X$ is invertible. Conversely every real direction $h$ in $E$ is obtainable from a spanning template by taking a basis of $W$ as its centered rows. Generic conditions on $h$ therefore give generic conditions on the template. One can recover the relation by signed minors.

Write $Q=X^{\mathsf T}X$ and $r_{ij}=|q_i-q_j|$. With the positive potential convention the virial and energy identities give
$$
 \operatorname{tr} Q=I>0,\qquad \sum_{i<j} w_{ij}/r_{ij}=U>0
$$
constant. The equation in the fixed space $W$ and its missing normal component are
$$
 \begin{aligned}
 r_{ij}^2 &=u_{ij}^{\mathsf T} Q u_{ij},\qquad
 X''=-X A,\qquad A=\sum_{i<j} w_{ij} r_{ij}^{-3} u_{ij}u_{ij}^{\mathsf T},\\
 0&=\sum_{i<j} w_{ij} r_{ij}^{-3}\Delta h_{ij}\,u_{ij}.             \tag{1}
 \end{aligned}
$$
Indeed differentiating the affine relation twice gives the last vector after multiplication by $X$. Invertibility near the initial instant suffices. The measurements of $Q$ are injective by polarization on an affine frame. A fixed array of lengths would imply a relative equilibrium by [the mechanical theorem](../../lean/Saari/MechanicsRigid.lean). Every such motion in space is planar, since projecting the acceleration onto the rotation axis and pairing with the axial coordinates gives a sum of positive multiples of squared axial differences equal to zero. Thus a putative motion has some varying length.

We use generic $h$ throughout. All the exclusions will be finite in number and algebraic. In particular take every $h_i$ and every $\Delta h_{ij}$ nonzero. Any three edges forming a forest have independent projected directions. Indeed their unprojected directions are independent by leaf elimination, and generic $h$ lies outside their span.

## 2. A trace-free quadratic form has few null edges

Let $C$ be a nonzero complex symmetric form on $W$ with trace zero. Say an edge is null if $u_{ij}^{\mathsf T} C u_{ij}=0$.

First take two disjoint **pairs of edges**, four distinct edges in all. The two direction planes of the pairs have nonperpendicular normals generically. To check this, let $D_1,D_2$ be the matrices with the two original columns of each pair in an orthonormal basis of $E$. The dot product of the cross products in $W$ is
$$
       \det \big(D_1^{\mathsf T}(1-hh^{\mathsf T}/|h|^2)D_2\big).
$$
The unprojected two-by-two matrix $D_1^{\mathsf T}D_2$ is nonzero. The two pairs each use at least three of five vertices, so some two of their edges meet. If it is invertible, choose $h$ perpendicular to the first pair. If it has rank one, expand the rank-one correction. After multiplication by $|h|^2$ the determinant is a nonzero constant times a product of two nonzero linear forms in $h$, since both column pairs are independent.

A triangle forces the restriction of $C$ to its direction plane to be zero by polarization. Its quadratic is the product of a normal form and another linear form. The trace condition makes their normals perpendicular. Two further null edges would force the second factor to vanish on their plane, contradicting the preceding paragraph. With just one additional null edge the projective form is unique. With just the triangle the forms lie on a projective line.

Now take four edges without a triangle. The space of trace-free forms null on them is one-dimensional and its nonzero members are invertible. To see this, a singular **real** such form must have two opposite nonzero eigenvalues, so its null cone is the union of two perpendicular planes. Each plane can contain at most two of the directions by forest independence. This contradicts the normal test. The linear constraints admit a nonzero real solution by counting dimensions. Two independent real solutions would give a singular real member by the odd degree of the determinant on their pencil. Complexification proves the assertion.

It remains to exclude five null edges with no triangle. The graph is a five-cycle or a four-cycle with a pendant edge. Let $S$ be the hollow symmetric matrix of the ten quadratic measurements. Put $g_i=m_i h_i$ and $x_{ij}=g_i g_j S_{ij}$. Then
$$
       \sum_{j\ne i} x_{ij}=\alpha g_i,\qquad
       \sum_{i<j} \frac{x_{ij}}{h_i h_j}=0 .                     \tag{2}
$$
The first equation follows because $Sg$ is constant. Expand the squared distances of the projected label points, using $\sum g_i=0$ and their affine relation. The second follows from the trace formula. In detail the projected points are $\operatorname{proj}_W(e_i/m_i-\mathbf1/M)$, with weighted covariance the identity on $W$.

The complementary five edges form either a five-cycle or a triangle with a path of length two attached. On either graph the row sums determine the edge entries uniquely, by removing leaves and then solving on an odd cycle. Hence $\alpha\ne0$, and we set $\alpha=1$. On the five-cycle $123451$ the solution has $x_{12}=g_1+g_2+g_4$. On the other graph label the path $135$ with 5 in the triangle, so $x_{35}=g_3-g_1$. In each case multiply the last equation in (2) by the two $h$ variables for the designated edge. On setting both to zero with the other three nonzero and $\sum g_i=0$, only the designated entry remains and is nonzero. This proves that (2) fails generically.

## 3. At infinity the distance record is a curve

Take the projective closure of the list of ten signed lengths on the real analytic arc, in coordinates $[r_{12}:\cdots:r_{45}:1]$. All polynomial identities of the arc persist there. The closure is irreducible because analytic germs have no zero divisors. At infinity the ten squared homogeneous lengths are the measurements of a nonzero trace-free $C$. Let $Z$ consist of the zero homogeneous lengths. It is nonempty since the positive constant $U$ would otherwise be zero there. Section 2 gives $|Z|\le4$.

At a boundary point take an algebraic curve through it with generic point on the ordinary open set where all lengths are finite and nonzero. This standard curve selection follows, for instance, by general hyperplane cuts through the point avoiding the smaller-dimensional excluded components. On the normalization put $z=1/r_e$ for any nonzero homogeneous coordinate $e$. Write orders relative to $z$, with $\operatorname{ord} z=1$. Every $r_e$ outside $Z$ has order $-1$. Inside $Z$ all orders exceed $-1$, and the largest is at least zero by the potential. Taking the leading part of the normal equation in (1) shows the edges of largest order have dependent directions. Thus they include either a triangle or four edges with no triangle.

If $Z$ contains a triangle, take a nonzero real normal $n$ to its plane in $W$. Every other edge has nonzero projection on $n$. A fourth edge of $Z$ is impossible. After projection on $n$ that edge would have inverse cube of order below three with every other surviving term of order three. For just the triangle, write $C=nv^{\mathsf T}+vn^{\mathsf T}$ with $v$ in its plane. The leading projected equation becomes
$$
             \sum_{ij\notin Z}
           \frac{w_{ij}\Delta h_{ij}(n\cdot u_{ij})}
                {[\,2(n\cdot u_{ij})(v\cdot u_{ij})\,]^{3/2}}=0,       \tag{3}
$$
where any choices of signs are allowed. On the projective line of $v$ the seven linear factors in $v$ are nonzero with distinct roots by Section 2. Thus this algebraic equation has only finitely many solutions. Indeed near a root a single term diverges. Equivalently multiply the left sides for every choice of signs to get a nonzero rational function after choosing an affine chart.

For four edges without a triangle the normalized $C$ is already fixed up to scale. There are finitely many graphs and finitely many projective square-root choices. Thus the hyperplane at infinity meets the closure in a finite set. Since the lengths vary and a hyperplane section has codimension one, the closure has dimension exactly one.

### No force coefficient can diverge at a pole

The largest order is attained on **all** of $Z$. For a triangle this is clear by minimal dependence. For the other graph every three edges are independent. Write $\lambda_{ij}$ for the leading coefficient of $w_{ij}/r_{ij}^3$ on $Z$. Its list is unique up to scale. It satisfies
$$
           \sum_{ij\in Z}\lambda_{ij}\Delta h_{ij}d_{ij}\in\mathbb C h ,
$$
since projection to $W$ gives zero.

If $Z$ is a triangle or a four-cycle, the left side must be zero because at least one label is outside the cycle. Orient the edges cyclically. Up to scale $\lambda_{ij}=1/\Delta h_{ij}$ by the cycle flow equation. The other possibility is a spanning tree on five labels. In that case normalize the left side to $h$ and sum over the component $B$ containing $i$ after removing $ij$. This gives
$$
           \lambda_{ij}=\frac{\sum_{a\in B}m_a h_a}{h_i-h_j}.        \tag{4}
$$
The numerator is not identically zero on $h_i=h_j$. For example, on the centered space proportionality to $h_i-h_j$ would make the coefficients of $h_i,h_j$ in the weighted cut functional, after subtracting a multiple of the centering equation, opposite, with every other coefficient zero. No proper cut separating them has this property for positive masses and five labels.

If the largest order were positive, the leading pole in $U$ would require a choice of cube roots satisfying
$$
                \sum_{ij\in Z}(w_{ij}^2\lambda_{ij})^{1/3}=0 .
$$
This fails generically. Approach $h_i=h_j$ on any one edge, keeping other differences nonzero and its numerator nonzero. One term diverges and all others stay bounded. Take the product over all root choices to express the exclusion by a nonzero rational function. Consequently all lengths on $Z$ have order **zero**, and the matrix $A$ in (1) is bounded at the pole. Its limit $A_0$ is a nonzero scalar multiple of the real symmetric matrix with the above edge weights. We use these real representatives when discussing its eigendirections.

## 4. The equation of the leading Gram matrix

The physical time derivative will be denoted by a prime. It acts on a finite extension of the field of the distance curve containing
$$
       P=X^{\mathsf T}X',\qquad K=P-P^{\mathsf T},
                      \qquad T=(X')^{\mathsf T}X' .
$$
Here is the finite-extension argument, following the [velocity method](../two-modes.md) of the four-body analysis. At a real full-rank configuration choose an instantaneous orthogonal frame making the positions algebraic in their distances by triangular factorization. Apply the same frame to velocities, without differentiating the frame. The $j$th derivative of $U$ is a polynomial in the centered velocities with coefficients algebraic in the framed positions and lengths. Its degree-$j$ part is precisely that derivative for free linear motion. This follows by the chain rule, since differentiating a velocity lowers degree.

Those top forms have no common nonzero complex velocity at this real configuration. Otherwise the free potential would be constant near zero. Continue the free-line square roots along a ray avoiding their finitely many zeros. Terms with nonconstant squared distance tend to zero at infinity. The terms they would remove all start positive. Thus every squared distance is constant on the free line. The velocity differences are then null and mutually orthogonal by polarization, hence belong to a single complex null line if any is nonzero. The position differences between distinct velocity classes are perpendicular to that line, and span all position differences by subtracting through another class. This contradicts full rank.

By projective compactness a finite list of the top forms suffices at the given point. Properness of projective space gives the same property over the generic point on the finite position cover. Homogenize the corresponding full equations for the vanishing derivatives of $U$. Their velocity fiber misses infinity and so is finite. All scalar products above are therefore algebraic over the curve. These products and the lengths generate a differential field by (1) and $Q'=P+P^{\mathsf T}$. Neither positions nor a moving frame must be meromorphic in physical time.

At a place above a pole, normalize $z$ as before and set $\eta=\operatorname{ord}(z'/z)$. It is finite since a nonconstant real analytic germ has nonzero derivative as a germ. In a finite Puiseux extension the derivative is $z'\,d/dz$ by uniqueness of extension of a derivation in characteristic zero. It raises the order of an element of nonzero order by exactly $\eta$. For a unit, first subtract its constant coefficient. In particular $\eta\ge0$. Otherwise differentiating an entry of lowest order of the phase Gram matrix, which has a pole because $Q$ does, would contradict its linear first-order system with bounded coefficients from (1).

Put $C=(z^2 Q)_0$, where the subscript denotes the constant term of a bounded expansion. Let $\beta=-2(z'/z)_0$, possibly zero. Then $(z^2 Q^{(j)})_0=\beta^j C$. We will show
$$
       \boxed{\ \beta^4 C+2\beta^2(A_0 C+C A_0)
              +[A_0,[A_0,C]]=0\ }.                              \tag{5}
$$
Here $[B,D]=BD-DB$ and $\{B,D\}=BD+DB$. Indeed
$$
 \begin{aligned}
 Q''&=2T-\{A,Q\},\qquad K'=[A,Q],\\
 2T'&=-\{A,Q'\}-[A,K],\\
 Q'''&=-2\{A,Q'\}-\{A',Q\}-[A,K],\\
 Q^{(4)}&=-2\{A,Q''\}-3\{A',Q'\}-\{A'',Q\}-[A',K]-[A,[A,Q]].
 \end{aligned}
$$
By the equation for $K'$, $K$ has order at least $-2-\eta$. Since $A=A_0+O(z^\epsilon)$ for some $\epsilon>0$, the order of $A'$ is at least $\epsilon+\eta$ and that of $A''$ at least $\epsilon+2\eta$. Thus even the term $z^2[A',K]$ has positive order. Taking the leading part proves (5). This use of the skew products avoids guessing an angular velocity at the pole.

## 5. Excluding the four-edge graphs

For any such graph $A_0$ has simple spectrum generically. To see this choose two adjacent edges $ij,jk$ and let the three $h$ entries approach a common nonzero value with gaps $s^2,s$ respectively. The remaining two entries can be chosen distinct from each other and the common value, maintaining centering. In a tree the two cut numerators in (4) can be kept nonzero in the limit. In fact if both outside labels belong to the same side of a cut, the opposite side has just some of the three equal entries. If they are separated, varying one outside entry varies the numerator. In a cycle both numerators are one. The remaining weights stay bounded. The two selected directions tend to independent vectors since both limiting $d$'s are perpendicular to $h$.

Thus, up to a common scalar, one eigenvalue has size comparable to $s^{-2}$, a second to $s^{-1}$ and the third stays bounded. For the two selected rank-one terms alone this follows from their trace and the product of their two nonzero eigenvalues, equal to the product of their weights times the squared area of their two directions. Adding a bounded real symmetric matrix changes ordered eigenvalues by bounded amounts. This proves generic simplicity by the discriminant.

In the real orthonormal eigenbasis, let $\alpha_i$ be the three eigenvalues including the common complex factor, and set $t=\beta^2$. For every nonzero entry $C_{ij}$ equation (5) gives
$$
        t^2+2(\alpha_i+\alpha_j)t+(\alpha_i-\alpha_j)^2=0.       \tag{6}
$$
Here $i,j$ index modes. Both $\operatorname{tr} C$ and $\operatorname{tr}(A_0 C)$ vanish. The latter follows from the null edges. If $t\ne0$, at most one diagonal entry can be nonzero by (6), hence none by trace. But $C$ is invertible by Section 2. All three off-diagonal entries must then be nonzero. Subtracting the two equations in (6) for pairs sharing index $i$ gives
$$
             2t+\alpha_j+\alpha_k-2\alpha_i=0
$$
for each choice of $i$. This contradicts simplicity.

If $t=0$, $C$ commutes with $A_0$ by (6). We now check that this is generically false, without a mass specialization. Approach a single equality $h_i=h_j$ on one chosen edge. After rescaling the real representative of $A_0$ by $h_i-h_j$, its limit is a nonzero multiple of $d_{ij}d_{ij}^{\mathsf T}$ on the limiting $W$. Keep the cut numerator nonzero if applicable. If commutation were an identity, unit-normalized real null forms from Section 2 would have a nonzero limiting form commuting with this rank-one matrix. The direction $d_{ij}$ would be its eigenvector with eigenvalue zero, by the null requirement.

Project the other three directions perpendicular to $d_{ij}$ inside the limiting $W$. They give three distinct lines generically. Indeed each two of them together with $d_{ij}$ form a forest of three edges. Their three original directions span a three-space in $E$. The equality $h_i=h_j$ allows $h$ to vary in $d_{ij}^\perp$ in $E$, which is not that three-space since it does not contain $d_{ij}$. Avoid each of the three spans. The limiting form now descends to a binary quadratic vanishing on three lines, impossible for a nonzero form.

Commutation is algebraic in these data. For example write the equations in $E$ using the projection $1-hh^{\mathsf T}/|h|^2$, with the form extended by zero on $h$. Existence of a nonzero solution of the linear system including commutation is a minors test. The limiting contradiction therefore excludes commutation generically.

## 6. Excluding the triangle

Let $Z$ be the triangle on $1,2,3$. Write $T_0$ for its plane of directions in $E$ before projection and $P_0$ for their plane in $W$. Up to the common scalar the three cyclic weights are $1/\Delta h_{ij}$. The operator on $E$ built from the three $d_{ij}d_{ij}^{\mathsf T}$ kills $h$ and $T_0^\perp$. Its rank is exactly one, since the projection of $h$ to $T_0$ is nonzero and the operator itself is nonzero by its individual off-diagonal entries in label coordinates. Thus $A_0$ has one nonzero eigenvalue on a line in $T_0\cap W$, and is zero on the perpendicular plane. The image line lies in $P_0$.

Write $C=nv^{\mathsf T}+vn^{\mathsf T}$ as in (3). Since $n$ is killed by $A_0$, (6) applies to the two components of $v$ in $P_0$. The component along the image line requires $t$ equal to the negative of the nonzero eigenvalue. The perpendicular component requires $t=0$. They cannot both occur. If $v$ is along the image line, its fourth and fifth entries are zero, so edge 45 is null as well. This was excluded in Section 3.

For the remaining component we can give $v$ explicitly. Put
$$
 \bar h_T=\frac{\sum_{i\le3} m_i h_i}{\sum_{i\le3}m_i},\qquad
 f_i=\begin{cases} h_i-\bar h_T&i\le3,\\0&i=4,5,\end{cases}
 \qquad \theta=\frac{\langle f,f\rangle}{\langle h,h\rangle}.
$$
Then $v=f-\theta h$ is in $P_0$ and perpendicular to the image line, since $f$ is the orthogonal projection of $h$ onto $T_0$. It is nonzero generically. A normal $n$ is obtained by subtracting the weighted mean from the list $(0,0,0,m_5 h_5,-m_4 h_4)$. Since $n,v$ are centered and perpendicular to $h$, their products with $u_{ij}$ are simply their differences.

Equation (3) now fails generically. Approach $\bar h_T=0$ with $h_4,h_5$ nonzero and opposite in sign, keeping the total weighted mean zero. Then $\Delta n_{45}\to0$ while $\Delta h_{45}$ and $\Delta v_{45}=-\theta\Delta h_{45}$ have nonzero limits. All six other terms can be kept bounded. Indeed on the limiting hyperplane choose fixed nonzero $h_4,h_5$ with $m_4 h_4+m_5 h_5=0$ and take the triple to be a small nonzero multiple of a centered triple with all entries nonzero. Then $\theta$ is quadratic in size to leading order, so every $\Delta v_{i\alpha}=(1-\theta)h_i+\theta h_\alpha$ is nonzero for $i\le3$ and $\alpha=4,5$. The corresponding $\Delta n$ are nonzero as well. The 45 term alone diverges as $|\Delta n_{45}|^{-1/2}$. The product over signs therefore gives a nonzero rational obstruction. This argument uses a specialization only to disprove an identity, without requiring an orbit at the specialization.

All possible poles have been excluded. A nonconstant meromorphic length on the compact normalization would have a pole, which proves the theorem.

## Scope

The masses were arbitrary and positive. The exclusions concern the **one direction of affine dependence** $h$. They allow equal masses and unrestricted angular momentum. The proof does not show that a five-body constant-inertia motion must keep its affine dependence fixed. It also does not treat a special fixed direction where the algebraic tests fail.

## Explicit examples with no genericity left to check

The [integer replay](check_five.py) checks an individual relation
$$
             (m_i h_i)_{i=1}^5=(13,37,-71,53,-32)
$$
for each of the three mass lists
$$
 (1,1,1,1,1),\qquad (2,3,5,7,11),\qquad (10000,100,7,3,1).
$$
For each list, every spatial frame together with the fifth point specified by this relation is covered. The relation is realizable since its entries sum to zero and the last entry is nonzero.

Here is what the finite calculation proves. Nonzero proper subsums of $g$ exclude loss of independence on every three-edge forest. The script also checks distinct entries of $h$. Use the five linear equations $Sg=\alpha\mathbf 1$ with $\alpha$ eliminated and $\sum w_{ij} S_{ij}=0$. These give four difference rows and one trace row on the ten squares. With the five coordinate rows for each of the 252 five-edge sets, the resulting matrix always has full rank. This gives the no-five assertion, uniqueness for four edges and the distinct projective roots required in (3). On each of the 140 four-edge sets with no triangle, lift the one-dimensional kernel back to a Gram operator on labels by double centering. The script checks its rank three, noncommutation, vanishing traces of $C$ and $A_0 C$, and the nonzero cubic discriminant of the force on $W$. In checking these conditions any common nonzero factor on $C$ or $A_0$ is immaterial. For all ten triangles it tests (3) on the only remaining direction. For both graph sizes it checks the cube-root obstruction in Section 3.

All nonvanishing tests are performed modulo the prime $100000007$. Every denominator used is a unit there. The sums of radicals are tested for **every** sign or cube-root choice up to a common factor. Their product over all choices is rational and can be reduced modulo this prime. The roots used in the test are enumerated in the quadratic extension and verified by powering. No vanishing in characteristic zero could give a product nonzero in this reduction. The zero traces and the eigenvector identity are consequences of the exact equations and are also checked as consistency tests. The finite verification is separate from the generic proof.
