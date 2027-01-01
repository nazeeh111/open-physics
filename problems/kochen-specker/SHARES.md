# The largest two-neighbour probability

**The maximum is $0.02237796947713547\ldots$.** This gives an exact answer to the [two-neighbour question in Round 36](https://github.com/bwesterb/ks/blob/b7138762ce4d7dfaf2d4d3cabce9f4bd8969db2c/robot-research/notebook/36-the-cap-rule.md). In particular, using 0.0226 as an upper bound is justified for real rays in dimension three.

Choose a point $P$ uniformly on the unit sphere. A ray with unit representative $v$ is selected if $|P\cdot v|>t$, where $t=1/\sqrt2$. No two perpendicular rays are selected. A basis is missed if none of its rays is selected. We can ignore equalities at the threshold because they have probability zero.

Fix a basis and two other rays $u,v$, each perpendicular to a *different* member of the basis. The event of interest is that the basis is missed while **both** $u$ and $v$ are selected. Let $h$ be the largest possible probability over all such configurations.

After an orthogonal transformation, a maximizing arrangement has basis the coordinate axes and

```math
 u=(0,c,s),\qquad v=(c,0,s),\qquad c=\sqrt{1-s^2},
 \qquad 4s^3-s-1=0,\quad 3/4<s<4/5.
```

The proof gives uniqueness up to exchange, changes of representatives and orthogonal transformations. It is elementary up to the final numerical enclosure. We give two exact ways to check that enclosure.

## 1. Reduce two angles to one

First allow different parameters $s_1,s_2$ in $[0,1]$, with $c_i=\sqrt{1-s_i^2}$. Choose the signs of the representatives and axes so that the two rays have nonnegative coordinates, with their common nonzero coordinate in the last position. If either ray coincides with an axis the probability is zero, so we work in the open interval.

Write $P=(x,y,z)$. If the basis is missed, all three absolute coordinates are below $t$. To select $u$, the two terms $c_1 y,s_1 z$ must have the same sign. With opposite signs their difference in magnitude would be less than $t$. Similarly $x,z$ must agree in sign. Only the positive octant and its opposite contribute.

In the positive octant, selecting $u$ automatically gives $x<t$ by orthogonality. Selecting $v$ similarly gives $y<t$. Thus the only remaining restriction from the basis is $0<z<t$. At height $z$ write

```math
 R=\sqrt{1-z^2},\quad x=R\cos\phi,\quad y=R\sin\phi,\quad
 L_s(z)=\frac{t-sz}{\sqrt{1-s^2}\,R}.
```

The available angles satisfy $\sin\phi>L_{s_1}(z)$ and $\cos\phi>L_{s_2}(z)$. Put $A_s(z)=\arcsin(\min(1,L_s(z)))$. Their total length is

```math
 \left[\frac{\pi}{2}-A_{s_1}(z)-A_{s_2}(z)\right]_+,
 \qquad [x]_+=\max(x,0).
```

Surface area in these coordinates is $d\phi\,dz$. Convexity of the positive part bounds this length by the average of the two lengths obtained by using the same parameter twice. This proves that the supremum is attained in the symmetric problem. Moreover, if the symmetric maximum is unique, both parameters must equal it.

## 2. Differentiate the symmetric area

The symmetric probability is

```math
 H(s)=\frac{1}{2\pi}\int_l^r
       \left(\frac{\pi}{2}-2\arcsin L_s(z)\right)\,dz .
```

The factor is $2/(4\pi)$, accounting for opposite octants. The active interval is given by $L_s(z)<1/\sqrt2$. With $c=\sqrt{1-s^2}$ this becomes

```math
 (1+s^2)z^2-2\sqrt2\,s z+s^2<0,\qquad
 l=\frac{s}{\sqrt2+c},\quad r=\min\left(t,\frac{s}{\sqrt2-c}\right).
```

The upper root reaches $t$ at $s=1/3$. Both endpoints of the integral are either constant or have zero integrand. Differentiating on each open branch gives

```math
 2\pi H'(s)=\frac2{c^2}\int_l^r
    \frac{z-st}{\sqrt{t^2 c^2-(z-st)^2}}\,dz
    =\frac2{c^2}\big(D(l)-D(r)\big),
 \quad D(z)=\sqrt{t^2c^2-(z-st)^2}.
```

All denominators are positive on this closed integration interval for $0<s<1$. The differentiation uses smooth functions there before applying the positive part. The formulas agree at the change of branch.

The derivative has the sign of $l+r-2st$, since $r>l$. Below $1/3$, the sum of the roots is $2\sqrt2\,s/(1+s^2)>\sqrt2\,s$. Above $1/3$, with $r=t$, its sign is the sign of

```math
                    \sqrt2(1-s)-(2s-1)c .
```

This is positive through $1/2$. For $1/2<s<1$ both terms are positive before subtraction. Squaring and dividing their difference by $1-s$ gives $1+s-4s^3$. This polynomial is strictly decreasing there and changes sign between $3/4$ and $4/5$. This proves the claimed unique maximum. The degenerate endpoints have zero area.

## 3. Two independent evaluations

For the first calculation use the maximizing $s$. Set $\theta=\arcsin((z-st)/(tc))$, $w=\tan(\theta/2)$, and $F(z)=\pi/2-2\arcsin L_s(z)$. An antiderivative on the active interval is

```math
 zF(z)-2t\theta
 -2\arctan\frac{(1-st)w-tc}{s-t}
 +2\arctan\frac{(1+st)w+tc}{s+t}.
```

Indeed $F'(z)=2(s-tz)/((1-z^2)D(z))$. Integrate by parts and use

```math
 \frac{z(s-tz)}{1-z^2}=t+\frac{s-t}{2(1-z)}-\frac{s+t}{2(1+z)} .
```

The substitution for $\theta$ cancels $D$, and the half-angle substitution gives the two arctangents. The [first reader](tools/shares.py) brackets the cubic root with integers and rounds outwards on a grid of step $10^{-42}$. It evaluates arctangents by three half-angle reductions and an alternating series with its first omitted term bounded explicitly. Machin's identity supplies $\pi$.

The [second reader](tools/lens.py) uses the boundary of the region, without the antiderivative. In the positive octant it is a spherical triangle with small-circle sides. Put

```math
 a=\sqrt{(1-l^2)/2},\qquad b=t(1-s)/c,\qquad d=\sqrt{1/2-b^2}.
```

The vertices are $(a,a,l),(d,b,t),(b,d,t)$. There is one horizontal interval at each height between $l$ and $t$, with the side arcs on $P\cdot u=t$ and $P\cdot v=t$. These are the shorter arcs. At the optimum $l+t=2st$, and along either side the height on its circle runs monotonically from below its centre height to above it, with the other positive horizontal coordinate nonzero. The top arc stays in the positive quadrant.

At the first vertex the inward unit normals are $(u-tP)/t$ and $(v-tP)/t$. The interior angle is the supplement of their angle. At either top corner replace one normal by $-(e_3-tP)/t$. Thus the interior angles are $X,Y,Y$, with

```math
 X=\arccos(1-2s^2),\quad Y=\arccos(2s-1).
```

Subtract the respective circle centres from the endpoints and divide the dot product by the squared radius $t^2$. This gives angular lengths $Z,Z,W$ around the three circles, where

```math
 Z=\arccos\big(2(a(d+b)+lt)-1\big),\qquad W=\arccos(4bd).
```

The signed geodesic curvature on the unit sphere is $+1$ on the two inward cap boundaries and $-1$ at the top, where the cap is excluded. Each arc length is its angular length times $t$. Gauss–Bonnet therefore gives the exact value

```math
                  \boxed{h=\frac{X+2Y-\pi-2tZ+tW}{2\pi}}.
```

The second calculation uses rational bisection and Taylor bounds on cosine. It checks the defining angles without evaluating an inverse trigonometric function numerically.

## 4. One neighbour

For comparison, the sharp share $k$ when only one specified neighbour must be selected is

```math
       k=-1-t+\frac{2(1+\sqrt2)}{\pi}\arccos(\sqrt2-1).
```

This is the one-neighbour constant in the [cap rule](https://github.com/bwesterb/ks/blob/b7138762ce4d7dfaf2d4d3cabce9f4bd8969db2c/robot-research/notebook/36-the-cap-rule.md). To see optimality, slice perpendicular to the one axis orthogonal to the neighbour. In each allowed sign sector of the other two coordinates, the interval where the basis is missed is centred on the bisector. The selection interval of the neighbour has a fixed width for this slice and gives the greatest intersection when centred there too. The bisecting neighbour does that simultaneously at all heights.

Its selection probability $1-t$ loses two disjoint lens probabilities, one for each of the axes it bisects. Each lens is the intersection of two caps of radius $\pi/4$ with centres separated by $\pi/4$, together with the antipodal copy. The spherical triangle of the two centres and one crossing has all sides $\pi/4$, so all three angles equal $B=\arccos(\sqrt2-1)$ by the cosine rule. The two boundary arcs have length $2tB$ each and the interior angles are both $\pi-B$. Thus the lens with its opposite has probability $1-(1+\sqrt2)B/\pi$. Subtraction gives the expression above.

Both [integral](CHECKS.md#check-shares) and [arc](CHECKS.md#check-lens) calculations imply

```math
 \begin{aligned}
 0.050714289123842&<k<0.050714289123843,\\
 0.022377969477135&<h<0.022377969477136 .
 \end{aligned}
```


~~~sh
python3 -B tools/shares.py
python3 -B tools/lens.py
~~~
