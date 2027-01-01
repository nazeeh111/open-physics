# Two paths give a bound of eight on the field degree

The [one-exception result](QUARTIC.md) says that a minimum set whose rays each obey one linear relation, with a single exception, needs at most a quartic extension followed by square roots. Here is a way to go further when there are **two** exceptional rays. The test uses how the rays are connected.

Let $K$ be a subfield of the real numbers. Work in dimension three with the ordinary inner product or a positive definite metric over $K$. In the perpendicularity graph of a minimum Kochen–Specker set remove the rays having coordinates over $K$. Consider one remaining connected component $C$. Its field $L$ is generated over $K$ by the coordinate ratios within all its rays.

Call a ray in $C$ **regular** here if it lies in a plane defined over $K$. Otherwise call it **exceptional**. The three coordinates of an exceptional ray are linearly independent over $K$. The term is relative to the chosen field.

**Two-path theorem.** Suppose $x,y$ are the only two exceptional rays in $C$ and do not belong to a common basis. If there are two paths between them in $C$ having no edge in common, then

```math
                            [L:K]\le 8.
```

The paths may share vertices. They must avoid the removed rays. An exact nine-ray example at the end shows that two local path equations can really require degree eight. It is colourable.

Even without two paths, the field of a component with just two exceptions has transcendence degree at most one. If the two exceptions share a basis and either belongs to a second basis, its degree over $K$ is at most eight as well. With just the common basis at each, one may need a parameter for the third ray. A single quadratic extension of that parameter field suffices.

The proof uses the conic of a pair of moving mates, also studied in [the three-conic argument](https://github.com/bwesterb/ks/blob/4f76384f43a8f9e3e76b4096bc32a9cb10aa70cd/robot-research/math-model/rigid-pieces/072f-three-conics.md), and the [orientation obstruction](https://github.com/bwesterb/ks/blob/4f76384f43a8f9e3e76b4096bc32a9cb10aa70cd/robot-research/math-model/rigid-pieces/072e-orienting-every-ray.md). Neither a size cutoff nor a graph enumeration is needed.

## 1. Why a rational sweep is impossible

Every ray has at least three neighbours, and no placement preserving the edges can identify two labels. Otherwise a colouring of the smaller image pulls back, contrary to minimum cardinality. Extra perpendicularities in a new placement are allowed.

Suppose the placement of one component could be written in rational functions of one parameter, preserving all its edges and all edges to the fixed rays identically. Clear denominators, homogenise and remove common factors separately at every vertex. Each resulting vector is nonzero throughout the real projective parameter line. In either chart a common zero would have supplied a common factor. The orthogonality identities persist. Other components can stay fixed.

In such a sweep no ray $p$ can be represented by a nonvanishing linear vector. For three neighbours $u,v,w$ consider

```math
           \det(p,u,v)\det(p,v,w)\det(p,w,u).
```

Each factor is nonzero because the two neighbours are distinct directions in $p^\perp$. The product has odd degree in the homogeneous parameter since the neighbours occur twice each and $p$ three times. Its sign must change between antipodes of the unit circle. This contradiction is the only orientation obstruction needed below.

## 2. Acquiring an exceptional ray from one neighbour

Each regular ray lies in a unique $K$-plane. As in [the transport proof](QUARTIC.md#1-the-obstacle-to-motion), an edge between regular rays transports directions by an invertible linear map between their planes. Given **any** neighbour within $C$, a regular ray is determined by intersecting its plane with the perpendicular plane of that neighbour. The two planes differ since the neighbour is not a $K$-ray.

Suppose an exceptional $x$ has a basis $x,u,v$ with $u,v$ regular. They have distinct plane normals $a,b$ over $K$, neither parallel nor perpendicular. The two mates are linear vectors of a common projective parameter $s$ by transport along their edge. Their common normal $X(s)$ is quadratic. It spans the three-dimensional space as $s$ varies. For instance take orthonormal coordinates **just for this check**, with $a=(0,0,1)$ and $b=(h,0,k)$, $hk\ne0$. From $u=(s_0,s_1,0)$ take $v=b\times u$. Then

```math
                   X=(h s_1^2,-h s_0s_1,k(s_0^2+s_1^2)).
```

Its coefficients are independent. In the original coordinates one uses the inverse metric matrix after each cross product. All parametrisations are over $K$ by choosing a $K$-basis of the starting plane.

The parameter is recoverable from $x$, since $u$ is the unique line in $a^\perp\cap x^\perp$. Any known neighbour $q$ thus leaves at most a quadratic choice for $x$. The equation $q\cdot X(s)=0$ is a nonzero polynomial by the span calculation.

**Propagation consequence.** If each of $r\ge1$ exceptional rays in a component has a basis with two regular mates, the whole field is obtained from one parameter by at most $r-1$ quadratic steps. Start at one such exceptional ray and follow a spanning tree. If one exceptional ray has two such bases, [the distinct-conics test](QUARTIC.md#2-a-conic-through-two-known-directions) starts the tree in degree at most four. In that case $[L:K]\le 2^{r+1}$. This argument works for any number of exceptions, in particular if no two are adjacent.

## 3. Two exceptions in separate bases

Every basis through either exception now has two regular mates. Choose one basis at each and use parameters $s,t$, giving vectors $X(s),Y(t)$. In each component of the regular rays alone choose one ray adjacent to either exception. Such a ray exists by connectivity. If it is adjacent to $x$, say with plane normal $a$, start it at

```math
                         D^{-1}(a\times X(s))
```

for metric matrix $D$, and propagate through its component by linear transport. Use the analogous construction at $y$ if starting there. These vectors are nonzero at the actual parameters. All coordinates are therefore known over $K(s,t)$, and conversely both parameters are recoverable. Here and below one projective parameter contributes just the ratio of its two entries, using a chart containing the placement.

Every unused edge imposes one of the following equations.

* A polynomial in just one parameter, homogeneous of degree at most four.
* A polynomial homogeneous of degree two in $s$ and two in $t$. Call this **bidegree $(2,2)$**. Any common vector factors may be left in these formulas, since none vanishes at the actual point.

A nonzero one-parameter equation gives degree at most four for the corresponding parameter. Section 2 then gives degree at most eight for the field. So assume all one-parameter equations are identities.

### How the paths supply different equations

Take a simple path from $x$ to $y$ in $C$. If it is a direct edge, its equation is $X^\mathsf{T}D Y=0$, with a matrix of rank three.

Otherwise let its first and last regular rays have plane normals $a,b$. Propagate along just that path from $D^{-1}(a\times X)$, and take the scalar product of the last ray with $Y$. This gives

```math
                         X^\mathsf{T} M Y=0 .
```

The linear map from $X$ to the last regular vector has rank two, kernel the line $a$, and image $b^\perp$. Thus the matrix $M$ has rank two, with left kernel $a$ and right kernel $b$. This also works with just one intermediate ray. We can add this equation to the system whether or not the path lies in the particular tree used to write the other vectors.

Two paths with different first edges give nonproportional matrices. If neither is direct, their first rays have different plane normals. Otherwise the two first rays would both be the single intersection of one plane with $x^\perp$. The same conclusion holds for paths with different last edges. Substitution of $X(s),Y(t)$ preserves linear independence of the forms since the three coordinate polynomials on each side are independent. Thus the path test actually needs only different first edges **or** different last edges, which is weaker than having no common edge.

## 4. The common-factor issue

Two distinct equations could share a curve of solutions. Ignoring such a curve would leave a gap in a degree count.

Take the greatest common divisor of all nonzero residual equations, including the two path equations. Work with the homogeneous coordinates on two projective lines. No irreducible factor of this divisor over $K$ can have bidegree $(2,2)$, since the two path equations are not proportional. Every factor therefore either uses just one parameter or has degree one in at least one parameter.

No such factor can vanish at the actual point. A factor involving one parameter only allows the other to vary freely with the first fixed. For a factor linear in one parameter, solve for that parameter using the other. If both coefficients vanish at the actual value of the other parameter, keep that value fixed and vary the first freely. Otherwise the solution is rational on an open interval about the actual value. All residual equations then hold identically along the resulting rational family.

This family supplies the impossible sweep in Section 1. Indeed the mate of the varying exceptional ray in its chosen basis is linear in the free homogeneous parameter. The spanning-tree formula for the mate agrees with that linear direction near the actual point, since orthogonality to the exception determines it in its prescribed plane. The linear vector may therefore be used throughout by polynomial identity. All other vectors are nonzero at the actual point, so none vanishes identically. Clearing common factors extends the sweep through all exceptional parameter values.

Divide out the common divisor, which is now known to be nonzero at the point. The remaining equations have finitely many common zeros and at most eight distinct common points over an algebraic closure. Here are details of the count.

* After dividing out the common divisor all the remaining nonzero equations have the same bidegree. Take one of these bihomogeneous forms. Choose a $K$-linear combination of the others avoiding every irreducible factor of the first over the algebraic closure. Each factor rules out a proper linear subspace of coefficients, since a factor shared by every form would, together with its conjugates, give a common factor over $K$. Finitely many proper subspaces cannot cover the coefficient space over the infinite field $K$.
* The resulting two projective curves have no common component. Two curves of bidegrees $(a,b)$ and $(c,d)$ on a product of projective lines have intersection number $ad+bc$. This is Bézout's formula here. Each divisor is the sum in divisor class of its two degrees of coordinate fibres. Fibres of the same type have zero intersection and fibres of different types intersect once. Each degree is at most two, so the intersection number is at most eight.
* A finite zero set over $K$ gives algebraic coordinates, and characteristic zero makes their extension separable. Its distinct embeddings give distinct projective points since the two parameter ratios generate the field. Thus the field degree, including both parameters together, is at most eight.

This proves the two-path theorem. For larger degree with two exceptions in separate bases, both exceptions would have to be private, and **every** path between them within the component would have to use the same first and last edges.

## 5. When the two exceptions share a basis

Write that basis as $x,y,z$, with $z$ regular. If $x$ has another basis, write $X(s)$ as in Section 2. Any other basis at $x$ avoids $y$ by uniqueness of their common perpendicular. The fixed plane of $z$ gives $z$ by a quadratic vector in $s$, then $y$ is the common normal of $x,z$ and has degree at most four. The other regular pieces propagate from $x$ or $y$ in degree at most four. The residual equations have degree at most eight. They cannot all vanish identically, since that would give a sweep with a linear mate of $x$. This gives the degree bound, and interchanging the exceptional rays covers the symmetric case.

If neither has another basis, first adjoin the coordinate ratios of $z$. This costs at most one scalar because it lies in a $K$-plane. Now $x$ varies on the projective line of $z^\perp$, and $y$ is its perpendicular mate. Both have linear representatives in this new parameter. All remaining pieces can be propagated linearly from them. Any piece containing $z$ can instead be propagated from its known value. Again some equation must survive by Section 1, this time of degree at most two. This finishes all the transcendence-degree assertions.

## 6. Why an octic can arise locally

Work over the rationals with the ordinary metric. Put

```math
  X=(t,-1,1+t^2),\qquad Y=(1+s^2,s,-1).
```

Use the bases with respective mates $(1,t,0),(-t,1,1)$ and $(0,1,s),(1,-s,1)$. Join $X,Y$ directly and also by the path $X,u,v,w,Y$, where

```math
       u=(1,-1,-2)\times X,\qquad
       v=(2,-2,1)\times u,\qquad
       w=(1,1,1)\times v .
```

The two path equations are $X\cdot Y=w\cdot Y=0$. Write the coefficients of these equations in the order $s^2,s,1$. The cross product of the two coefficient rows is $(C,B,A)$ where

```math
 \begin{aligned}
 A&=-7+9t+t^2+5t^3,\\
 B&=7-2t+8t^2+3t^4,\\
 C&=14-7t+13t^2-t^3+5t^4 .
 \end{aligned}
```

Take a root in $(7/5,3/2)$ of

```math
 B^2-AC=9t^8-25t^7+48t^6-121t^5+172t^4-219t^3+256t^2-203t+147 .
```

The signs at the endpoints differ. The polynomial is irreducible by reduction modulo eleven. The [exact check](tools/octic.py) tries every monic divisor of degree one through four. In particular $A\ne0$, so $s=B/A$ works. Reduction modulo the octic verifies all 36 pairs, distinctness, and coordinate ranks three at $X,Y$ and two everywhere else. The field contains $t$ and is generated by it. For a marking take $X$ and $(0,1,s)$. This is an example of the degree of the local equations alone.

Run `python3 -B reproduce.py octic` for the [verification](CHECKS.md#check-octic).
