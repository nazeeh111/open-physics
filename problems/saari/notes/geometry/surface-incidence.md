# A distance surface requires three vanishing spokes at infinity

**Proposed theorem.** Let four positive Newtonian masses in three dimensions have constant centered inertia on a collision-free orbit. If the signed distance closure is a surface, its hyperplane at infinity has a component on which **the three zero homogeneous edges are a star**. This result does not assume algebraic independence of the masses.

The star is specific. A star of three *nonzero* homogeneous edges is the complementary case of a triangle of zeros. The latter may occur locally in this argument. We impose no hypothesis about the rank at a real instant or about single-valuedness in complex time.

We use the [adjacent](surface-mixed-adjacent.md) and [disjoint](surface-disjoint.md) two-zero exclusions, the [three-zero path](surface-path.md), the [triangle of zeros](surface-triangle.md) and the [finite adjacent obstruction](all-adjacent.md). The aim here is to eliminate the possibility of a surface whose only components at infinity have one zero or a triangle of zeros. Squaring the projective coordinates is a finite map. A curve at infinity has at least one generic zero by the potential identity and at most three by the inertia equation. All uses of the word “line” below refer to the projective space of these **squared** coordinates.

## A forbidden point where two components might meet

There cannot even be a **point** at infinity with precisely two adjacent homogeneous zeros. To see this, use affine projective coordinates obtained by setting a nonzero homogeneous length to one, and let $t$ be the homogenizing coordinate and $a,b$ the two zero homogeneous lengths before squaring. Work at a point over this point on the finite normalization of the surface. All other homogeneous lengths are units locally. Thus
$$
             Uab=t(w_a b+w_b a+ab F)
$$
with $F$ regular there and with the positive mass products $w_a,w_b$. No prime divisor through this point can have both $a,b$ vanishing identically. At infinity this follows from the adjacent two-zero exclusion and finiteness of normalization. In the affine chart it follows from the finite adjacent obstruction, since all other lengths are units generically on such a divisor. At any prime on which just $a$ vanishes the displayed identity gives $\nu a=\nu t$, and similarly for $b$. Hence $t/(ab)$ is regular in codimension one in this normal local ring, so belongs to it. Dividing the identity by $ab$ now gives $U=0$ at the chosen point, impossible.

## A component with the single zero 12

Use the notation $u,W_3,W_4$ of [the one-zero proof](infinity.md). All vectors are initially multiplied by a reciprocal maximal length $z$. The edge 12 has physical length tending to $m_1m_2/U$. Write $a_j=W_j^2$, $b_j=2u_*\cdot W_j$ on the leading motion. The letters $a,b$ of the previous paragraph will no longer be used. In the limiting motion $u_0=A u_*$ when $u_*\ne0$, $W_j$ are affine, and
$$
    s_{1j}=a_j+\alpha A b_j,\qquad s_{2j}=a_j-\beta A b_j,
   \quad \alpha=\frac{m_2}{m_1+m_2},\quad\beta=1-\alpha .
$$
Here $s$ denotes the leading squared array and $w_{ij}=m_i m_j$. At a natural clock $A$ is harmonic. At a faster clock it is affine. The [single-zero setup](surface-single.md) verifies the nondegenerate initial plane assumption, including the case $b_3=b_4=0$ at the generic point.

We prove that the four crossing squares split into cancelling pairs, either by rows or by diagonals. A cancelling pair $i,j$ of edges satisfies $s_i/s_j=(w_i/w_j)^2$ and its signed weighted reciprocal sum vanishes. In particular at the generic initial point of this component
$$
                  \sum_{e\ne12} w_e/\sqrt{s_e}=w_{34}/\sqrt{s_{34}}.    \tag{1}
$$
The signed branches throughout are those inherited from the chosen divisor, not fresh positive roots.

### Natural time

If some $a_j b_j\ne0$, apply the target comparison of [the one-zero proof](infinity.md) in the independent time and exponential variables. A simple root of a crossing square is impossible unless the leading reciprocal coefficient cancels there, by the order $7/2$ versus $5/2$ mismatch. At a double root the factor of two has the same consequence. For a column the two targets of $A$ are distinct nonzero constants over the rational functions of the time variable. Each must therefore be shared by a different column and the matching must be a bijection. A straight matching gives two row pairs. Reversed order gives the diagonals and requires $\alpha=\beta$ by comparing target ratios. On a matched pair the two affine expressions in $A$ are proportional, and cancellation requires their ratio to equal the fixed squared weight ratio with the opposite signs for the roots. Indeed the ratio is independent of $A$ and cancellation holds identically at a generic preimage of the target. It therefore holds in the germ at the initial time too.

If both $a_j b_j$ vanish as functions, the case of two vanishing $a_j$ contradicts inertia and $s_{34}\ne0$. The case of one vanishing $a_j$ and the other $b_k=0$ is excluded by the simple-zero or the single exponential calculation immediately after (1) of [the earlier surface argument](surface-single.md). That step uses only the negative real ratio of the two squares in column $j$. The case where both $b_j$ vanish is treated below. These alternatives concern the whole leading germ, so isolated zeros of the coefficients introduce no extra cases.

### Faster time

The argument before the discriminant test in [the earlier surface note](surface-single.md) gives a complete list with no generic mass assumption. Group varying squared lengths by proportionality in time. Each group cancels reciprocally by the polynomiality of the spectator sum. The ratios of all squares cannot remain constant since the fast motion is affine with nontrivial residue motion. Thus there are either two varying groups of size two and one constant edge, or a single varying triple and two constant edges. A pair has nonzero weighted square sum since the squares have positive ratio. For two pairs and a singleton, inertia consequently expresses the singleton as a linear combination of both parameters with two nonzero coefficients. The resulting projective line contains a point with just 12 and the singleton zero. The forbidden-point argument forces the singleton to be 34. The pairing is by rows, diagonals or columns.

## A varying triple in the fast case is impossible

The weighted square sum of the varying triple is zero by inertia and its weighted reciprocal sum is zero by cancellation. No two of these three squares can have real ratio. Otherwise, up to a complex scale, all three are nonzero real with at least one of each sign. In the reciprocal sum one sign class is a singleton in the real or imaginary direction, an impossibility. The two remaining nonzero squares have negative real ratio.

Let the squares in the triple be multiplied by a common scalar $p(\tau)$ with $p(0)=1$ and $\deg p\le2$. The remaining pair is constant. The Gram matrix of three relative position vectors is $G_0+pG_1$, with $G_0$ formed from the constant pair and $G_1$ from the triple. This is the Gram matrix of an actual affine matrix in $\tau$. Its determinant is a polynomial square.

If the triple is a triangle or a path, $G_1$ has rank three. For a triangle use the three null spokes from the fourth vertex. For a path use the three successive null vectors along the complementary path. The two successive pairings are half of two nonzero squares and the third involves the third square minus the other two. It cannot vanish by the positive weighted square relation and the absence of real ratios. A linear $p$ gives a cubic determinant and is impossible. For quadratic $p=p_*+c\tau^2$ after translation of time, write the affine matrix as $Y+\tau V$. Then $V$ is invertible and $YV^{-1}$ is skew since the linear Gram term vanishes. Write $K=YV^{-1}$. The pencil is
$$
                 V^{\mathsf T}(\tau^2\mathrm{Id}-K^2)V .
$$
Every three-dimensional skew matrix is cross product by some complex vector $k$, so $K^2=kk^{\mathsf T}-(k\cdot k)\mathrm{Id}$. The pencil must have rank at most one at $\tau^2=-k\cdot k$.

This is impossible anywhere on the pencil. A nonzero rank-one symmetric Gram matrix gives the squared differences of four scalar coordinates. Zero edge 12 would identify labels 1 and 2. At $p=0$ the four zero edges connect all vertices, which would also kill the two nonzero squares. At $p\ne0$ it would require $s_{13}=s_{23}$ and $s_{14}=s_{24}$. Either one pair of squares in the triple is equal, or two of its members must have the same negative real ratio as the two constant edges. Both contradict the preceding observation. Rank zero is plainly impossible.

For a star triple relabel to give the three varying squares $s_{13}=x p,s_{23}=y p,s_{34}=v p$. Put $s_{14}=b,s_{24}=d$. Inertia gives $d=-m_1 b/m_2$ and $m_1 x+m_2 y+m_4 v=0$. The Gram determinant up to a fixed nonzero scalar is
$$
            (b-d)(d x-b y)p+(x-y)[b y-d x-(b-d)v]p^2 .
$$
Both coefficients are nonzero by the displayed relations and the absence of real ratios in the triple. This polynomial has two distinct simple finite roots. Substituting a nonconstant polynomial of degree at most two cannot give a square, since at most one finite value can be a critical value of such a polynomial. This excludes all triples.

## The column pattern

For two cancelling columns write $s_{13}=\kappa s_{23}$, $s_{14}=\kappa s_{24}$ with $\kappa=(m_1/m_2)^2$. The Gram determinant on the corresponding line is proportional to $-(\kappa-1)^2s_{23}s_{24}s_{34}$. For $\kappa\ne1$ there are three distinct projective roots by inertia, so the quadratic-map discriminant argument of [the earlier surface calculation](surface-single.md) excludes the fast case. A natural-time matching already gave rows or diagonals, except when both $b_j$ vanish. Thus the only outstanding initial pattern is
$$
                         s_{13}=s_{23},\qquad s_{14}=s_{24}.
$$
This also applies to the untreated natural-time branch even if no signs have been chosen yet. Its projective image is the whole line defined by these two equalities and inertia.

The two observer vectors $W_3,W_4$ at the initial limit span a nondegenerate plane at its generic point. The leading binary vector is null and perpendicular to both, hence zero. The binary vector $u$ has some positive order $\delta\le1$, the upper bound following from $u^2=z^2 r_{12}^2$ and the nonzero limiting physical length. The leading $u_0$ remains zero in time by the derivative bounds, and the first nonzero vector $U_\delta=[u]_\delta$ solves
$$
 U_\delta''=-\omega^2 U_\delta\quad(h=1),\qquad
 U_\delta''=0\quad(h\to0),\qquad \omega^2=(m_1+m_2)/(m_1m_2/U)^3 .
$$
All coefficients of the observer vectors through order one are affine in time since their acceleration has order at least three.

The spectator sum $F_0$ is constant. At fast time this follows from polynomiality. At natural time $F_0'''+\omega^2 F_0'=0$ by the leading radial equation since $u_0=0$, and the algebraic $F_0$ must be constant. The three linear forms $a_3,a_4,s_{34}$ have separate zero loci on this initial line. By separating square classes and rational poles of the affine motions, any varying group cancels reciprocally at the initial point. Each initial reciprocal involves a separate linear form, so a subsum can vanish at the generic point only by cancellation within each column involved. In particular $s_{34}$ is constant. If one $a_j$ is constant so is the other by inertia.

Both being constant is impossible. The affine $W_3,W_4$ would have constant Gram matrix, hence zero leading velocities as their plane is nondegenerate. As in the fast affine argument, all leading projective, logarithmic scale and frame derivatives would vanish. This contradicts minimal normalization at fast time. At natural time it makes the inertial derivative increase the order of every vector strictly, contradicting the first nonzero binary equation. Thus both columns must cancel, in particular $m_1=m_2$. The sign of each opposite root now stays fixed on the local branch.

Write $Y=W_4-W_3$ and $Z=(m_3 W_3+m_4 W_4)/(m_3+m_4)$ on reductions. Both squares are nonzero constants by fixed $s_{34}$ and inertia. Hence $Y',Z'$ are null and perpendicular to their respective affine vectors. The leading angular momentum is a positive linear combination of $Y\times Y'$ and $Z\times Z'$ by the two-center decomposition. Its bilinear square is zero, since the original constant square was multiplied by $z^4h^2$. Each summand is null, and if nonzero is parallel to the corresponding derivative because the cross product of a nonisotropic vector and its perpendicular null vector is proportional to that null vector. If both are nonzero, nullity of the sum makes them parallel. This gives a common null direction perpendicular to the nondegenerate plane of $Y,Z$, impossible. So just one derivative is nonzero. In particular $a_3,a_4$ are nonconstant affine polynomials with distinct simple roots.

We now use the first hidden binary term. The coefficient of $F$ at order $\delta$ has the form
$$
      F_\delta=\text{polynomial in }\tau+
         \sum_{j=3,4} c_j\, (U_\delta\cdot W_j)\, a_j^{-3/2},
                     \qquad c_j\ne0 .
$$
This follows by differentiating the two opposite inverse roots. Terms common to the two squares cancel, and the difference is $2u\cdot W_j$ with nonzero coefficient. Before order $\delta$ only the 34 term survives and has polynomial coefficients because its leading square is constant. In the scaled radial identity (1) of [the one-zero proof](infinity.md), the coefficient at this order of $(r_{12}^2-B^2)/z$ is a nonzero multiple of $F_\delta$ plus a polynomial, where $B=m_1m_2/U$.

At fast time the same equation implies $F_\delta'''$ is polynomial since the right side has the positive-order factor $h^2$ and all lower terms are polynomial. Thus $F_\delta$ is polynomial. The two distinct simple roots force both affine-vector products $U_\delta\cdot W_j$ to vanish identically by their separate square classes. At natural time regard $\tau$ and $\eta=\exp(i\omega\tau)$ as independent. At a zero of $a_j$ the order-$\delta$ force contractions have pole order at most $5/2$, since they use $U_\delta,U_\delta'$ and at most one derivative of the leading observer force. The third derivative of $(U_\delta\cdot W_j)a_j^{-3/2}$ has pole order $9/2$ or $7/2$ for a numerator of order zero or one, respectively. The first derivative term cannot cancel it. Thus this numerator, of degree at most one in $\tau$ over the Laurent field in $\eta$, vanishes identically for both $j$ in this case too.

For $\delta<1$, $U_\delta$ is a nonzero null vector at the initial point perpendicular to the nondegenerate observer plane, impossible. For $\delta=1$ it has constant nonzero square. At natural time both constant coefficient vectors of the harmonic $U_\delta$ are perpendicular to that same plane by independence of $\tau,\eta$. A harmonic scalar multiple of a fixed nonisotropic vector cannot have constant nonzero square. At fast time all three vectors $U_\delta,Y,Z$ are affine. Their Gram determinant is a nonzero constant times $Y^2 Z^2-(Y\cdot Z)^2$, with $Y\cdot Z$ nonconstant affine. This has two distinct simple roots and cannot be a polynomial square. This excludes the column pattern.

## The global obstruction

Suppose no component has three generic zero spokes. All remaining components in squared coordinates are either a triangle of zeros or one of the row and diagonal lines just classified. A row or diagonal line with exceptional edge 12 has the following incidences.

* If both crossing groups are nonzero, only 34 can vanish in addition to 12.
* If one group vanishes, the zero graph is a star for the row pairing or a path for the diagonal pairing. This point does not belong to a triangle of zeros. In the star case the two remaining crossing squares have positive ratio, whereas 34 has opposite ratio by inertia. A different exceptional edge on that star would have to be a row pairing too, forcing one of the two crossing squares to have positive ratio to 34, impossible. In the path case 12 is the middle edge of the zero path, uniquely specified by the zero set. No other exceptional edge can give this path.

By connectedness of the hyperplane section as in [the single-zero argument](surface-single.md), either all components have a triangle of zeros, or all have exceptional edge 12 or 34 after relabeling. The first possibility is excluded by [the triangle proof](surface-triangle.md). In the second case consider the polynomial in the physical signed lengths
$$
           B=\left(\frac{U r_{12}}{w_{12}}-1\right)
             \left(\frac{U r_{34}}{w_{34}}-1\right).
$$
At a generic point above a component with exceptional edge 12, (1) gives $U-w_{12}/r_{12}\sim w_{34}/r_{34}$. Thus $B$ tends to one. The same holds exchanging the edges. It has no other possible divisorial poles on the finite normalization, so $B$ is the constant one. But on the real arc $U>w_{12}/r_{12}+w_{34}/r_{34}$ by positivity, giving $B>1$. This contradiction proves the proposed theorem.
