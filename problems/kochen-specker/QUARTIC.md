# One exception to a linear equation per ray

In a smallest real Kochen–Specker set, put the rays in any orthonormal coordinate frame. Suppose that, with one exception, each ray $(a,b,c)$ satisfies **some** nontrivial linear equation

```math
                    u a+v b+w c=0
```

with rational coefficients. Different rays may use different equations. Then the coordinate ratios of the exception together generate a field of **degree three or four** over the rationals. The entire configuration can be built over that field by adjoining square roots.

There are two qualifications. The exception must really be an exception. When there is none, square roots alone suffice, by the [linear-relations theorem](https://github.com/bwesterb/ks/blob/fc643c9bff2ede85dbea3c751d5b6224357bb236/robot-research/math-model/fields/049h-linear-relations.md). Also, the theorem uses minimum cardinality. Knowing only that each individual deletion allows a colouring gives no licence to identify two rays during a motion.

The [parallel proof in note 072d](https://github.com/bwesterb/ks/blob/4e9b346f8c18d71f66194e99d53e717cd43a3d57/robot-research/math-model/rigid-pieces/072d-one-ray-off-the-planes.md) gives the same degree bound. The argument here uses a conic to distinguish two bases through the exceptional ray. For two exceptions see the [two-path theorem](TWO.md).

## Statement over a general field

Let $K$ be any subfield of the reals. The scalar product may have any positive definite symmetric matrix over $K$. A $K$-ray has a nonzero representative in $K^3$, and a $K$-plane is given by one nonzero linear equation over $K$. The field of a ray is obtained by dividing all three coordinates by any nonzero one and adjoining the ratios to $K$.

In a **minimum** set take the graph of all perpendicular pairs and delete the $K$-rays. Call a remaining ray exceptional if it is on no $K$-plane. Consider any connected component of this graph.

* With no exceptional ray, the field of the component is quadratic over $K$.
* With exactly one exceptional ray $x$, the field of the component is the field of $x$, of degree three or four over $K$. The proof gives a polynomial of degree at most four for a single parameter generating this field.

Consequently, if the full coordinate field is transcendental over $K$, or its finite degree has a prime divisor greater than three, **two exceptional rays are joined by a path avoiding all $K$-rays**. Indeed if every component had at most one exception, its field would lie in the splitting field of a polynomial of degree at most four. The degrees of those splitting fields divide $4!$, and their compositum has degree dividing the product of their degrees. This also constrains any subfield, such as the extension of $K$ by all squared cosines.

## 1. The obstacle to motion

No assignment of rays to the labels preserving the original perpendicular pairs can identify two labels. Its image would be a smaller set. Each original basis must still consist of three distinct mutually perpendicular rays, so any colouring of the image would pull back. This observation allows **new** perpendicular pairs during a motion. Every ray belongs to a basis and has degree at least three, by deleting the ray and trying to put it back.

Here is a useful fact about a nonexceptional ray $p$ outside $K$. There is a unique $K$-plane $L_p$ containing it, since two distinct ones intersect in a $K$-ray. The only possible $K$-neighbour is the normal of $L_p$, whether or not that normal belongs to the set.

If $p,q$ are two adjacent such rays, perpendicularity transports one to the other by an invertible linear map between their planes, considered up to scaling. In coordinates on the two planes the pairing is a two-by-two matrix over $K$. It cannot have rank zero, since one plane cannot fit into the orthogonal complement of another. In rank one it factors into a product of two linear forms over $K$, so one of the rays would be a $K$-ray. Thus it has rank two. Apply this pairing to a variable vector on the first plane, obtaining a nonzero linear form on the second plane. Interchanging its coefficients and negating one gives a vector on its kernel line.

First suppose the component has no exception. For completeness, the following is the argument of the linked linear-relations theorem. Move one ray through its entire plane using a homogeneous parameter $(s,t)$, with $(0,0)$ excluded and proportional pairs identified. Transport along a spanning tree. Every other edge imposes a homogeneous quadratic in $s,t$. A nonzero one proves the claim since every vector is obtained by an invertible linear map.

If every equation vanishes identically, the entire component moves, each vector linear in $s,t$ and never zero. Three such vectors cannot form a basis throughout the motion. Their determinant would be a nowhere-zero homogeneous cubic, yet changes sign between antipodal points of the unit circle. Thus a basis through a moving ray $p$ has a fixed $K$-normal and a moving mate $q$. It cannot have two fixed rays as these would determine $p$. A further neighbour $r$ of $p$ must move too. Move $r$ to a ray in $L_r\cap L_p$. Now $r,q$ are both in $L_p$ perpendicular to $p$, so coincide. This proves the first case.

## 2. A conic through two known directions

Suppose $x$ is the unique exception in the component. Its neighbours cannot be $K$-rays. Fix one basis $x,y,z$, and let $a,b$ be nonzero $K$-normals to $L_y,L_z$. These planes must differ, since otherwise $x$ would be their normal. Also $a\cdot b\ne0$, since perpendicular normals give rank one in the transport test.

Write $y(s,t)$ in a $K$-basis of its plane and transport to $z(s,t)$. A representative $X(s,t)$ of their common normal is homogeneous quadratic. For an inner product with matrix $D$, use $D^{-1}(y\times z)$. It never vanishes on real projective parameters because $y,z$ are nonzero and perpendicular. At the original parameter it represents $x$.

For any such basis the exceptional direction lies on the conic

```math
         Q_{a,b}(X)=(a\cdot X)(b\cdot X)-(a\cdot b)(X\cdot X)=0 .
```

Indeed project the two normals to $X^\perp$. There the projections are perpendicular to $y$ and $z$ respectively, so have zero dot product. The same equation holds if one projection is zero.

This is a nonsingular conic. In orthonormal real coordinates, after rescaling $a,b$ to unit length, put $\rho=a\cdot b$. The three eigenvalues of its matrix are $(1-\rho)/2,(-1-\rho)/2,-\rho$, all nonzero. The parametrisation has infinitely many images. Otherwise continuity would make it constant, forcing $L_y=L_z=X^\perp$.

**One conic identifies its two normals.** If $Q_{c,d}$ vanishes throughout this parametrisation, it is proportional to $Q_{a,b}$. Two nonproportional conics cannot share infinitely many points of an irreducible conic, by Bézout's theorem. In orthonormal coordinates write $Q(X)=X^\mathsf{T}M X$. Then

```math
       Q(X)-\tfrac12\operatorname{tr}(M)(X\cdot X)
                   =(a\cdot X)(b\cdot X).
```

Unique factorisation recovers the unordered pair of normal directions. It follows that if two different bases through $x$ occur, the second conic gives a **nonzero quartic** after substituting $X(s,t)$. Otherwise the two normal pairs would be the same. At the actual exceptional $x$, intersecting each plane with $x^\perp$ determines its mate uniquely.

## 3. Why some equation survives even with just one basis

Delete $x$ from the component. Each piece has a neighbour $q$ of $x$. With $c$ a $K$-normal to $L_q$, assign $q$ the direction

```math
                        D^{-1}(c\times X(s,t)).
```

Here the ordinary cross product uses the coordinate vectors $c,X$. Its image after applying $D^{-1}$ is perpendicular to both for the given metric. This quadratic vector is nonzero at the actual parameter. Cancel any common homogeneous polynomial factor of the coordinates over $K$. The result has no zero at any real projective parameter. A common zero would give a common factor by the univariate greatest common divisor test, using either chart. Its degree is one or two since $q$ is outside $K$.

Use $y(s,t)$ directly as the starting vector of the piece containing $y,z$, and take the edge $yz$ in its tree. Transport throughout every piece as in Section 1. All resulting representatives have degree at most two. Every remaining perpendicularity is a homogeneous equation of degree at most four. Edges to $K$-rays are automatic. Every ray in this component is now defined over the field of the actual parameter. Conversely each starting neighbour is determined over the field of $x$, including $y$, whose ratio recovers the parameter.

Assume all the equations are identities. We have a motion of the full set, keeping the other components and $K$-rays fixed. Section 2 shows that $x$ lies in only one basis. Take any further neighbour $q$ of $x$. Such a neighbour exists by the degree bound. Choose a parameter at which $y$ lies on $L_q$, possible since it sweeps its complete line of directions. At that parameter either $q=y$, forbidden by Section 1, or $X$ is normal to $L_q$. In the latter case $X=c$ as rays.

The whole piece containing $q$ must now be moving **linearly**. If it contains $y$ this was built into the construction. Otherwise we may start its tree at $q$. Equivalently the map to $q$ agrees with $D^{-1}(c\times X)$ wherever that vector is nonzero. The common zero just found cancels a factor, giving degree at most one. A constant is impossible at the original non-$K$ ray. Transport through the piece preserves linearity.

Take a basis through $q$. It avoids $x$. By the cubic determinant argument its other members cannot both be moving in this piece. Hence it includes a $K$-ray. That ray must be $c$, the only possible $K$-neighbour of $q$. The motion has therefore made $x$ coincide with this fixed label, again impossible.

Some nonzero equation of degree at most four must vanish at the actual parameter. Dividing by the nonzero parameter coordinate gives the degree bound. The lower bound of three follows since three coordinates of $x$, after scaling one to 1, are linearly independent over $K$.

## 4. An exact test of the degree

The following example checks what the **two-basis calculation** can cost. It makes no claim to be a Kochen–Specker set. Work over the rationals in the ordinary metric, with $0<t<1$ satisfying $t^4+t^2-1=0$. Take

```math
 \begin{aligned}
 X&=(t,-1,1+t^2), &y&=(1,t,0), &z&=(-t,1,1),\\
 q&=(-(1+t^2),0,t), &r&=(1-t^2,2t,t).
 \end{aligned}
```

The triples $X,y,z$ and $X,q,r$ are orthogonal. The four mates lie on rational planes and $X$ does not. The first triple gives the parametrisation, and $q\cdot r=t^4+t^2-1$ is irreducible over the rationals by reduction modulo three. Thus degree four can genuinely occur in the local calculation.

Run `python3 -B reproduce.py quartic` for [exact polynomial checks](tools/quartic.py), including the root and all pair tests. The proof of the theorem itself does not require computation.
