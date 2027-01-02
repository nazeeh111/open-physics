# When can a spatial configuration keep all its affine relations?

A fixed affine relation is a list of numbers $a_i$ for which $\sum a_i=0$ and $\sum a_i q_i(t)=0$ throughout the motion. In space, any four affinely independent positions form a frame. Keeping every affine relation means each remaining label keeps the same barycentric coordinates in this frame. Both the lengths and the angles of the frame are free to change. This hypothesis concerns the **labels**. As a matter of kinematics, one can keep the scalar inertia fixed while changing these relations. Move a fifth point relative to four fixed frame points, then recenter and rescale to unit inertia at each time. This construction imposes no equations of motion.

**Theorem A.** Fix $N\ge6$ and any positive masses. For a generic spatial template $b=(b_1,\ldots,b_N)$ there are only finitely many classes of positive definite metrics, up to scale, for which Newtonian acceleration is affine in the labels of the template. Consequently any collision-free Newtonian motion
$$
 q_i(t)=X(t)b_i+y(t)
$$
on an interval, with $X$ invertible somewhere, is homothetic in the center-of-mass frame. In particular its scalar inertia $I=\sum_i m_i |q_i-\bar q|^2$ about the mass center $\bar q$ cannot be constant.

**Theorem B.** For $N\ge8$ one can choose **the same generic set for every positive mass vector**. Finiteness is asserted for each choice of the masses separately.

Here generic means outside a proper real algebraic subset of the space of templates. All tests used below are unchanged by an invertible affine change of template, or can be written in that form. In Theorem A the excluded set can depend on the masses. No genericity condition is imposed on velocities. The results concern an open set of **templates**. They do not say that an invariant motion exists for every template in that set.

## The force equations

Use $G=1$. Write $M=\sum_i m_i$, $\bar b=M^{-1}\sum m_i b_i$, $p_i=b_i-\bar b$, $\Sigma=\sum m_i p_i p_i^{\mathsf T}$. Put $u_{ij}=b_i-b_j$. For $C=X^{\mathsf T}X$ each squared distance is a linear measurement
$$
 \ell_{ij}(C)=u_{ij}^{\mathsf T} C u_{ij}=r_{ij}^2 .
$$
The six measurements of an affine frame determine $C$ by polarization. An edge is an unordered pair of labels. Index the edges by $e$ and orient them when writing their differences.

Say an edge list $\lambda$ passes the **affine force test** if some real matrix $D$ satisfies
$$
 m_i Dp_i=F_i,\qquad F_i=\sum_{j\ne i}\lambda_{ij}(b_i-b_j), \qquad \lambda_{ji}=\lambda_{ij}. \tag{1}
$$
This is a linear subspace of edge lists. It also has a complexification. The sum of the $F_i$ vanishes identically, which explains the fixed center in (1). Multiplying by $p_i^{\mathsf T}$ and summing gives
$$
 D\Sigma=\sum_e\lambda_e u_eu_e^{\mathsf T}. \tag{2}
$$
For Newtonian forces take $\lambda_{ij}=m_i m_j/r_{ij}^3$. The accelerations of an affine motion are affine functions of the template. When $X$ is invertible, applying $-X^{-1}$ to the centered equations of motion gives (1). The test at a metric is purely algebraic and makes sense without a trajectory.

## A necessary boundary graph

Suppose infinitely many positive definite metrics pass the test up to scale. Take signed projective length coordinates $[r_e]$. The conditions
$$
 (r_e^2)_e\in\operatorname{im}\ell,\qquad
 (m_i m_j/r_{ij}^3)_{ij}\text{ passes (1)}
$$
are homogeneous algebraic equations off the coordinate hyperplanes. There is a positive-dimensional irreducible projective component of the closure containing a point with real positive lengths and positive definite metric. Indeed the closure has finitely many components and infinitely many such points. Cut by hyperplanes through such a point to an irreducible projective curve through it, taking a component through the point at each cut. Each proper cut drops the dimension by one. Pass to the smooth projective normalization. The coordinates are sections of one line bundle of positive degree $d$, have no common zero, and each has $d$ zeros counted with multiplicity. These are the usual hyperplane section and divisor facts for projective curves. In particular one can choose a zero of any specified edge.

At any such point let $Z$ be the set of coordinates that vanish. The limiting nonzero complex quadratic form $C_*$ kills all the directions of $Z$, meaning $u_e^{\mathsf T}C_*u_e=0$ for these edges. Among $Z$ let $J$ consist of the coordinates with largest order of vanishing $s$. In a local trivialization multiply the Newtonian lists by the local parameter to power $3s$ and take the value at zero. This gives a complex solution of (1) with support **exactly** $J$. A real linear combination of its real and imaginary parts avoids the finitely many zero-coefficient lines, so there is a real solution with exactly that support as well. Its signs are unrestricted. This is the only passage to a boundary force. The zeros are complex, and none need be a physical collision.

## Which directions can a quadratic form kill?

For a generic template the following statement holds simultaneously for all simple graphs of edges on the labels.

* A nonzero quadratic form kills at most five edge directions, unless it kills exactly the six edges of two edge-disjoint triangles. These triangles can share a vertex.
* For two such triangles the common null forms constitute a line in the vector space of symmetric matrices. Its generator has rank two. The six measurements have rank five.

Here and below, a generic polynomial rank assertion for each of finitely many graphs can be imposed simultaneously. It suffices to exhibit a nonvanishing minor for each graph, since nonzero real polynomials have nonzero product.

To prove the statement consider six edges. Three edges of a triangle force the restriction of the form to the triangle's direction plane to vanish. Indeed two edges and their difference give polarization. The form is then the product of a normal linear form and another linear form. Each of the three remaining edge directions lies outside the plane generically. Hence the other factor vanishes on all three. Three edges span space generically unless they form a triangle, since directions on a forest can be prescribed independently. In the two-triangle case the two forced planes are distinct and the product of their normal forms gives exactly the stated kernel.

If there is no triangle, put $r=N-c$ where $c$ is the number of components including isolates. This is the number of edges in a spanning forest. For $r=6$ choose six directions whose symmetric squares form a basis. For instance take the coordinate directions and the three pairwise sums. For $r=5$ there is one cycle, of length at least four. Choose six generic directions whose symmetric squares are a basis and any three of which are independent. The cycle directions have a linear relation with no coefficient zero. Each individual direction is in the span of the others on the cycle, so the relation space is contained in no coordinate hyperplane. Scale the directions by the relation coefficients and integrate around the cycle. The other edges are free.

The remaining triangle-free possibility is $r=4$ and the graph on its active vertices is $K_{2,3}$. Indeed a triangle-free component on $v$ vertices has at most $\lfloor v^2/4\rfloor$ edges, by summing $\deg i+\deg j\le v$ over edges and applying Cauchy–Schwarz. With $r\le4$ six edges thus require one five-vertex component. A vertex of degree three has three independent neighbors and the last vertex must join all three. Degree four is impossible with six edges. Place the two hubs at $0,h$ and the other three vertices at $x,y,z$. Subtract the two null equations through each of the latter vertices. They make $Ch$ perpendicular to $x-h/2,y-h/2,z-h/2$, so $Ch=0$ generically. The projected directions of $x,y,z$ in the quotient by $h$ give three distinct lines there, forcing the remaining binary quadratic to vanish.

Finally, every vertex in a union of two edge-disjoint triangles has even degree. Two different six-edge subsets of a seven-edge graph differ by exchanging one edge and cannot both have that property. This proves the bound.

## Fixed masses

We show that **no** nonempty support $J$ among the above possibilities passes (1), for generic templates depending on the fixed masses. In any such support some active vertex has degree at most three. Its incident directions are independent. Hence $D=0$ is impossible. Write $c$ for the number of components of $J$ including isolates. Summing (1) on a component places its weighted center in the affine kernel $\bar b+\ker D$. Translating components independently makes their centers generic. The contribution of a bridge, an edge whose removal splits its component, lies in $\operatorname{im} D$ by summing (1) on one side.

**At least four components.** Four centers are affinely independent, forcing $D=0$.

**Three components.** Let $\Sigma_0$ denote the sum of the covariances internal to the components, with the same mass weights. It is positive definite generically. The within-component differences contain a forest of $N-3\ge3$ edges. The three centers span an affine plane with normal $n$, hence $D$ has rank one with kernel $n^\perp$. By (2) its image line is spanned by $\Sigma n=\Sigma_0 n$. A vertex of degree one or two exists, and its force is nonzero in the span of its incident directions. With the internal configurations fixed we may vary $n$ arbitrarily by translating components. Generically the image line misses this incident span except at zero.

**Two components.** Write $h$ for the center difference, so $Dh=0$. By (2), $\operatorname{im} D$ is perpendicular to $n=\Sigma^{-1}h$. The matrix $\Sigma$ is $\Sigma_0$ plus a positive multiple of $hh^{\mathsf T}$, and $\Sigma_0$ is again positive definite generically. Thus $n$ has direction $\Sigma_0^{-1}h$ and is generic under relative translation. This excludes every bridge.

A bridgeless support with at most five edges and two components for $N\ge6$ must be a five-cycle and an isolate. For the six-edge case there are two triangles, disjoint or sharing a vertex with an additional isolate. In the latter two cases take two private vertices of each triangle. Their centered vectors together with $h$ span space generically. To see this, first use the vectors relative to their component center. They are independent generically since another vertex has positive mass, and we can then choose $h$ freely. Their forces lie in that triangle's direction plane. Hence $\operatorname{im}D$ lies in the intersection of both planes, a fixed line excluded by generic $n$.

For a five-cycle orient its edges cyclically. Since $n\cdot F_i=0$, all $\lambda_{ij}(n\cdot u_{ij})$ are the same nonzero scalar in the cyclic orientation. Choose a nonzero affine dependence $a$ of the five vertices. Equation (1) implies
$$
 0=\sum_{ij\text{ cyclic}}\left(\frac{a_i}{m_i}-\frac{a_j}{m_j}\right)
             \frac{u_{ij}}{n\cdot u_{ij}} .
$$
At least one coefficient is nonzero since $\sum a_i=0$ and all masses are positive. Distinct directions give distinct polar planes. Multiplying out the denominators and evaluating on that coefficient's plane away from the others shows the vector identity fails for generic $n$. The dependence can be chosen by signed minors, so the exception is algebraic.

**One component.** Only a five-edge tree on six vertices remains. In the Euclidean label space perpendicular to $(\sqrt{m_i})_i$ use the five columns $d_e=e_i/\sqrt{m_i}-e_j/\sqrt{m_j}$ of a matrix $T$. They form a basis by leaf elimination. Put $M_0=T^{\mathsf T}T$. The matrix with columns $\sqrt{m_i}p_i$ has a generic three-dimensional row space $W$ in this label space, since those rows can be chosen arbitrarily there. In matrix form (1) says the symmetric operator $T\operatorname{diag}(\lambda)T^{\mathsf T}$ preserves $W$, hence also its orthogonal complement within the label space. Write the latter as the column space of $TH$ with $H$ a generic five-by-two matrix. We obtain
$$
 \operatorname{diag}(\lambda)M_0 H=HB
$$
for some two-by-two matrix $B$. It is invertible since all five coefficients are nonzero. Thus the projective points of any four rows of $H$ and the corresponding four rows of $M_0 H$ have identical cross ratio.

This is not a polynomial identity after clearing denominators. Choose an omitted row $j$ with some $(M_0)_{ij}\ne0$ for $i\ne j$, possible because adjacent edges have nonzero inner product. Vary just row $j$ of $H$ from zero in direction $v$. Initially the four other output rows $q_i$ can be chosen freely since the complementary principal submatrix is positive definite. They change at rates $(M_0)_{ij}v$. At four distinct projective points the cross ratio has nonzero derivative in each point separately, being fractional linear in that argument. Choose $v$ transverse to one row with nonzero rate. Rescaling that row independently rescales just its contribution to the derivative inversely. Thus the derivative is generically nonzero, while the input cross ratio stays fixed. All four input points can also be taken distinct since the principal submatrix is invertible. This contradiction settles the last graph. The test is independent of the basis of the two-plane, or equivalently can be written by minors on ordinary Grassmannian charts.

This proves the metric finiteness in Theorem A.

## Uniformity in the masses

For $N\ge8$ we can allow the component centers to depend arbitrarily on positive masses. We first reduce the possible boundary supports and then use the entire projective curve to exclude the ones left.

### Graphs with at most five edges

Four isolated vertices force $D=0$, and three force rank at most one. These ranks use affine independence of every four labels. In a forest with at most two edges there are at least four isolates. A forest with at least three edges forces $D$ invertible since the bridge directions span space. All component centers would then coincide. This is generically impossible for at least three components with a total of at most five forest edges. Indeed the first three components have affine spans with sum of dimensions at most five. Three independently translated affine spaces in $\mathbb R^3$ of these dimensions have empty common intersection generically. The two relative translations range over a six-dimensional space, while a common point requires their pair to lie in the image of a linear map from the three direction spaces.

For a graph containing a cycle with at least four edges, at most one further edge is available. With three or more isolates the rank is at most one. A cycle vertex of degree two forces the image line into its incident plane. Two adjacent such vertices have planes meeting just in the direction of their common edge. The force at the first of them cannot lie on this edge, since both coefficients are nonzero. This applies to the bare cycle and to a cycle with a pendant edge or a disjoint edge. A chord on a four-cycle leaves four isolates or more. With fewer than three isolates the only case is a four-cycle plus a separate edge and two isolates. Rank one is excluded as before. In rank two the affine kernel is the line through the isolates. It cannot contain the center on the separate edge, by affine independence of these four vertices.

For a triangle with at most two additional edges the only new cases have bridges. If the rank is one, a bridge direction forces the image line out of the triangle plane whereas a private triangle vertex forces it in. Two bridges require rank at least two. To have fewer than three isolates requires at least six active vertices and therefore two bridges. There is at least one isolate. Rank is exactly two. If one bridge touches the triangle the other must be a separate edge and two isolates remain. Their line misses that edge. Otherwise the triangle is a component. Its direction plane is invariant under $D$, by subtracting the equations $Dp_i=F_i/m_i$ there. The image plane contains both bridge directions and differs from the triangle plane. So the kernel direction lies in the triangle plane. The affine kernel line passes through the triangle center and is contained in that plane, contradicting the presence of an isolate outside it.

### Two triangles

Thus $J$ is the union of two edge-disjoint triangles. In particular $Z=J$, and **all six vanishing orders agree**. There are at least two isolates. If the triangles share a vertex there are at least three isolates, forcing rank one. For disjoint triangles both direction planes are invariant. In rank two the kernel direction would join two isolates and would lie outside both planes generically. The restriction to either plane would then be injective, forcing the image to contain both planes. This is impossible. Consequently $D$ has rank one in every remaining case. Its image is the intersection line $L_J$ of the two direction planes, by considering a private vertex on each triangle. Four isolates exclude this as well, so we need consider only $N=8,9$. For nine labels the triangles are disjoint.

For each omitted label $i$, set
$$
 z_i=\Sigma^{-1}(b_i-\bar b).
$$
Since $Dp_i=0$ and $D\Sigma$ is symmetric, the line $L_J$ is perpendicular to $z_i$. The vector $z_i$ depends on the entire template and the masses and is fixed across the curve.

We use one finite incidence fact about the **remaining** labels when $i$ is omitted.

> For seven generic points take all pairs of edge-disjoint triangles. For eight generic points take all pairs of vertex-disjoint triangles. The intersection lines of their direction planes are distinct. Any three of these lines contained in one plane come from three pairs with a common triangle. In fact every collection of at least three in one plane has a common triangle.

Here is an exact certificate. The [integer check](check_lines.py) uses the first seven or all eight of
$$
 (14,-184,25),\ (53,-32,-179),\ (29,63,-149),\ (-52,179,123),
$$
$$
 (22,123,-50),\ (-32,-180,-91),\ (60,11,71),\ (-91,-56,89).
$$
It takes cross products to form the triangle normals and then the intersection directions. Divide an integer triple by its greatest common divisor with the first nonzero entry made positive. Distinct normalized directions are distinct lines. Group every pair of lines by the normalized cross product giving its plane normal. The test finds 385 and 280 directions respectively. Exactly 35 planes contain more than two lines in the first case, with 22 each. Exactly 56 do in the second, with 10 each. In each group the intersection of the sets of triangles is nonempty. This proves genericity, since the forbidden coincidences and forbidden coplanarities require polynomial minors to vanish and the displayed sample avoids them. For larger collections one can use the same argument for each forbidden subset, or note that two distinct pairs have at most one common triangle. Relabeling gives the assertion simultaneously for every omitted label. This finite part uses no floating point calculation.

### The divisor count

Group the curve points at which at least one length vanishes by the six-edge sets $J$ above. Call the number of distinct sets $K$. Give each such set weight $w_J$, the sum of its common vanishing orders divided by $d$. Every edge has total weight one, so
$$
 \sum_J w_J=\binom N2/6.
$$
Each weight is at most one. In fact it is strictly less. If $w_J=1$, the six sections belonging to that set have identical zero divisors. Any ratio of two of them is then constant by compactness of the normalized curve. The corresponding six squared lengths are in fixed proportion. Their measurement map has rank five. Its inverse image of a fixed one-dimensional subspace has dimension at most two, so the projective metrics lie on a projective line. The metric map is nonconstant because each list of projective squares has only finitely many projective square roots. The line contains a positive definite metric. Its determinant has at most three distinct zeros. Each of our $K$ sets yields a singular metric, distinct because the zero sets differ. But $K\ge\binom N2/6>3$.

It follows that every edge occurs in at least two different sets. Thus $K\ge10$ for eight labels and $K\ge12$ for nine. Each label is omitted with total weight at least
$$
 \binom N2/6-(N-1)/2=(N-1)(N-6)/12>1.
$$
Indeed when present it has degree at least two. If $z_i\ne0$ then **at most two** sets can omit this label. Otherwise all their lines lie in $z_i^\perp$ and the incidence fact gives a common triangle, bounding the omitted weight by one.

At most one $z_i$ vanishes. With nine labels every set omits at least three and hence at least two with $z_i\ne0$. This gives at least $2K\ge24$ omissions against an upper bound of 18. With eight labels and all $z_i$ nonzero we get at least $2K\ge20$ against 16. In the final case of eight labels let $a$ be the one label with $z_a=0$. If $t$ sets include $a$ and $b$ sets have a shared triangle vertex, the seven other labels account for exactly $K+t+b$ omissions. This is because each set omits two labels, plus one if its triangles meet. The sum of degrees at $a$ is at least $2\cdot7$ since its seven edges each occur twice or more. This sum is at most $2t+2b$. Thus there are at least $K+7\ge17$ omissions against an upper bound of 14. This finishes Theorem B's finiteness assertion.

## From finite metrics to physical motion

On any connected open interval with $X$ invertible, continuity now fixes the metric up to scale. Use one physical configuration on this interval as a new template. Its metric is the identity. In the center frame the motion is $Y(t)=\rho(t)R(t)$ applied to these fixed positions, where $\rho>0$ and $R$ is orthogonal. The Newtonian equation reduces to
$$
 Y''=-\rho^{-3}YD
$$
with the **constant** force matrix from (1) at that configuration. Now $D\Sigma$ is positive definite by (2), so $D$ is similar to a positive definite symmetric matrix. Write $\Omega=R^{\mathsf T}R'$ and $\Omega v=\omega\times v$. Direct differentiation gives
$$
 D=-\rho^2\rho''\mathrm{Id}-\rho^3\Omega^2
    -\rho^3(\Omega'+2\rho'\Omega/\rho).
$$
The traceless symmetric part fixes $\rho^3(\omega\omega^{\mathsf T}-|\omega|^2\mathrm{Id}/3)$. This is zero identically or it fixes the direction line and the positive number $\rho^3|\omega|^2$. By continuity in the second case $\Omega=\rho^{-3/2}\Omega_0$ for a fixed nonzero skew matrix. The skew part of $D$ would then be $-\rho^{1/2}\rho'\Omega_0/2$. On the plane perpendicular to the axis the symmetric part is scalar. Reality of the eigenvalues of $D$ forces this skew part to vanish. Thus $\rho$ would be constant, making $D=-\rho^3\Omega^2$ singular. This contradiction leaves $\Omega=0$. The motion is homothetic with strictly negative scale acceleration by positivity of $D$. It cannot have constant inertia. The identities extend through the connected collision-free interval by Newtonian analyticity, and the scale cannot vanish there.

## Limits of the result

The fixed-affine-relations hypothesis is automatic at full rank for four bodies, where the normal force test is empty. For five bodies it gives only three linear scalar constraints on inverse cubes. The proof above requires six or more labels, with the indicated template genericity. A hypothetical nonrigid motion can also move its space of affine relations with time. No step of the proof rules this out. For the distinct case of two fixed real coefficient lists and a moving physical plane see [the two-pattern argument](../two-modes.md).
