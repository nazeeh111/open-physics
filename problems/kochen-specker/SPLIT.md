# The sharp angle for one split with two forced steps per branch

There is an exact answer to a short-proof question motivated by the [December 29 notebook](https://github.com/bwesterb/ks/blob/82ec0452d0e248f94567892b5dc9cfcf9e772ada/robot-research/notebook/27-loose-bases-and-angles.md#8-what-to-follow-up).

Mark two distinct rays $P,Q$. Immediately split on a single orthogonal triple. For each of its three members, try marking that member in addition to $P,Q$. Each branch must give a contradiction after at most two [forced steps](ANGLES.md), with no more choices. A branch directly contradicting a perpendicular pair costs zero. This convention allows all perpendicularity exclusions after any mark, and counts a fully blocked basis as a step forcing its last member. The split is immediate, with no preliminary forced steps.

**Theorem.** The largest possible absolute dot product of the two marked unit representatives in such a proof is

```math
 a_* = 0.78826070978037\ldots .
```

Equivalently their least possible angle is about $37.9767^\circ$. A 23-ray configuration attains it, and every equality case contains that configuration up to an orthogonal transformation. This is a constraint on a proof of incompatibility between two marks. The 23 rays themselves admit colourings.

The constant is specified algebraically below. The lower bound on the angle is a hand proof, including the optimization. The construction has an [exact certificate](cert/split.json).

## 1. Two projections from the same pole

Take three initial marks with positive unit dot products. As proved in [Section 1 of the angle bounds](ANGLES.md#1-relaxing-the-geometry), two steps to a contradiction require two perpendicular children, each generated from a pair of the initial marks. This reordering also works with the actual rays. A fully blocked basis has one member perpendicular to each of three existing marks. We can designate the member perpendicular to the penultimate mark as the final child and regard the other two as blockers. In a one-step contradiction, a child of $A,B$ is perpendicular to a third mark $C$. In the relaxed calculation take $C$ itself as a child of $A,C$, so the parent pairs share $A$. If the parent pairs coincide, their dot product is at most $1/3$, by the midpoint cap bound.

Suppose therefore that all three dots exceed $1/3$. The two parent pairs share one vector, say $A$, and the other parents are $B,C$. Write

```math
 u=A\cdot B,\qquad v=A\cdot C,\qquad w=B\cdot C .
```

Make $A$ vertical and scale $B,C$ to vertical component one. Their horizontal parts $b,c$ have lengths $\sqrt{1-u^2}/u,\sqrt{1-v^2}/v$. A child of $A,B$, scaled the same way, has horizontal part $b'$ satisfying $b\cdot b'=|b'|^2$, so $b'$ is a projection of $b$. Similarly the other child gives a projection $c'$ of $c$. Perpendicularity says $b'\cdot c'=-1$.

Consider the directions of $b,b',-c',-c$ in the plane. All three successive angles are acute or zero. The product of their cosines is $1/(|b||c|)$. If $\gamma$ is the angle from $b$ to $c$ in $[0,\pi]$, the sum of the three successive angles is at least $\pi-\gamma$. Concavity of the log cosine gives

```math
 \left(\frac{uv}{\sqrt{(1-u^2)(1-v^2)}}\right)^{1/3}
 \le \cos\left(\frac{\pi-\gamma}{3}\right).
```

Neither horizontal part can be zero. The left side is greater than $1/2$ because $u,v>1/3$. On this range $4x^3-3x$ is increasing. Apply it and use
$\cos\gamma=(w-uv)/\sqrt{(1-u^2)(1-v^2)}$ to obtain

```math
 (uv+w/3)^3\le uv(1-u^2)(1-v^2). \tag{1}
```


We may use the **largest** of the three dots as $w$ in this necessary condition, even if it was not the opposite edge in the original choice of parents. Indeed, putting $t=uvw$, (1) is

```math
 u^2+v^2+w^2+t-1\le \tfrac23 w^2-\frac{w^4}{27t}.
```

The right side increases with $w^2$ up to $9t$. All three squared dots are below $9t$, since every product of two dots is above $1/9$ and the third is at most one.

## 2. A bound for each branch

For the moment take constants $a_*,m$ satisfying

```math
 0.788<a_*<0.789,\qquad 0.259<m<0.260,\qquad
 (m+a_*/3)^3=m(1-m)^2,\qquad
 a_*=2/9+2\sqrt{1-a_*}/3+m . \tag{2}
```

The construction below proves existence.

Let $P\cdot Q=a\ge a_*$ with unit representatives chosen for positive dot. In the splitting basis write $b_i=P_i,\ c_i=Q_i,\ x_i=b_ic_i,\ d_i=|b_i-c_i|$. Then

```math
 \sum x_i=a,\qquad \sum d_i^2=2(1-a)=D .
```

Call an index small if $\min(|b_i|,|c_i|)\le1/3$. For such an index,

```math
 x_i\le 1/9+d_i/3. \tag{3}
```

At any other index the components must have the same sign, since $D<4/9$. Reverse that basis representative if necessary to make both positive. All three dot products exceed $1/3$.

In this latter case $a$ must be the largest of the three dots. Otherwise, say $b_i\ge a$ is largest. Apply (1) with $u=a,v=c_i,w=b_i$ and divide by $ac_i$. The left side is at least $a^2(c_i+1/3)^3/c_i\ge8a^2/9$, since the expression increases for $c_i>1/3$. The right side is at most $8(1-a^2)/9$, impossible since $a^2>1/2$.

Thus (1) holds with $u=b_i,v=c_i,w=a$. Since $(1-b_i^2)(1-c_i^2)=(1-x_i)^2-d_i^2$, expanding gives

```math
 (2+a)x_i+\frac{a^2}{3}+\frac{a^3}{27x_i}+d_i^2\le1.
```

The first three terms increase with $a$. At $a_*$ their sum as a function of $x_i$ reaches 1 at $m$, by (2), and is strictly increasing on $x_i\ge m$. Hence $x_i\le m$. Subtracting the expressions at $x_i$ and $m$ and keeping the reciprocal term on the favourable side gives

```math
 x_i\le m-\frac{d_i^2}{2+a_*}\le m-\frac{d_i^2}{3}. \tag{4}
```


## 3. How many small indices can there be?

* With none, $a\le3m<0.780$. With three, (3) gives $a\le1/3+\sqrt{3D}/3<0.711$.
* With just one, denote its difference by $d$. If $d\le0.54$, (3) and (4) give $a\le1/9+0.18+0.52-(2(1-a)-0.54^2)/3$. This implies $a<0.726$. If $d\ge0.54$, use the perpendicular unit vectors in the directions of $P+Q$ and $P-Q$. Their squared components at that index sum to at most one, so $x_i\le(1+a)/2-d^2/D$. The right side with $d=0.54$ is decreasing for $a\ge0.788$ and is less than $0.207$ there. The other two contribute at most $2m<0.520$.
* With two small indices, say 1 and 2, Cauchy–Schwarz gives $d_1+d_2\le\sqrt{2(d_1^2+d_2^2)}\le\sqrt{2D}$. Then (3)–(4) imply

```math
    a\le 2/9+\sqrt{2D}/3+m\le a_* .
```


This proves the asserted maximum, once we produce equality. It also shows that all three branches need not be of the same kind.

## 4. Exact equality construction

Let $r$ be the unique root in $(0.41226,0.41227)$ of

```math
 r^6-78r^4+8r^3+57r^2-8=0.
```

The signs at the endpoints differ and the derivative is positive throughout. Put $L=\sqrt{2r},\ H=1-3r^2,\ u=r(3-r^2)/(3H),\ z=2rL/(3H)$. Use the coordinate axes as the split and take

```math
 P=(u,1/3,z),\qquad Q=(1/3,u,z).
```

The polynomial ensures unit length. Let $m=z^2$ and $a_*=P\cdot Q=2u/3+m$. The second equality in (2) follows from $\sqrt{1-a_*}=u-1/3$. For the first, use

```math
 1-m=(1+r^2)^3/(9H^2),\qquad m+a_*/3=2r(1+r^2)^2/(9H^2).
```

The bounds in (2) follow by rational interval arithmetic.

Whenever a child $S$ below is named for parents $A,B$, include the three rays
$S,A\times S,B\times S$. They form a basis by the identity
$(A\times S)\cdot(B\times S)=(A\cdot B)|S|^2-(A\cdot S)(B\cdot S)$.
The two cross products are blocked by the marks $A,B$, so $S$ must be marked.

* For the first axis $e_1$, use parents $e_1,Q$. The two children are $e_1+Q\pm\sqrt3(e_1\times Q)$. They are perpendicular since $e_1\cdot Q=1/3$.
* For the second axis $e_2$, use $e_2,P$ in the same formula.
* For the third, use $e_3,P$ for child $(1,-r,L)$ and $e_3,Q$ for child $(-r,1,L)$. Their dot product is $L^2-2r=0$. The required projection identity reduces to $L(u-r/3)=z(1+r^2)$.

The [coordinate check](tools/split_angle.py) works with integer polynomials in $r,L,\sqrt3$. It reduces all zero tests by the defining equations and proves nonzero tests by rational intervals. It verifies all 253 pairs and all triples, yielding 23 distinct rays, 36 perpendicular pairs and seven bases. A separate search of the assignments verifies that $00,01,10$ are possible values on $P,Q$, whereas $11$ is impossible. See the [log](CHECKS.md#check-split_angle). A [second calculation](tools/split_check.py) substitutes $r=L^2/2$, works modulo a degree-twelve polynomial in $L$, and checks independence of every pair by its Gram determinant. It reconstructs the perpendicularities and all three contradictions directly from the coordinate array. See its [separate log](CHECKS.md#check-split2).

~~~sh
python3 -B tools/split_angle.py
python3 -B tools/split_check.py
~~~

## 5. Why equality needs all 23 rays

Equality in Section 3 requires two small indices. They have equal differences, and the remaining difference vanishes. At each small index equality in (3) requires two like-signed nonzero components of magnitudes $1/3$ and $1/3+\sqrt{1-a_*}$. The larger component belongs to a different seed at the two indices because the seeds have the same norm. After permuting and reversing coordinate vectors we obtain exactly $P,Q$ above.

On the first two branches the three parent correlations are $1/3,a_*,u$ with $u>a_*$. A one-step contradiction is impossible by the symmetric test. The two-child argument with different parent pairs would still give (1) for the largest opposite edge. Indeed the cube-root bound is still at least $1/2$, and all squared dots remain at most $9t$. The argument in Section 2 with $c_i=1/3$ then gives the same impossibility. Thus both children use the pair of dot $1/3$. For this pair the midpoint cap has radius exactly $45^\circ$, so the children must be opposite boundary points. Equality in the arithmetic-geometric mean bound giving this cap requires equal dot products with the two parents. This fixes the two child rays up to exchange.

On the third branch a one-step contradiction is also impossible, as is seen by substituting $a_*,z,z$ in the symmetric test. Since all dots are above $1/3$, the bound on the right of (1) after rearrangement in Section 1 is strictly increasing in the squared opposite dot. The largest dot is uniquely $a_*$, and (1) is an equality at that value. Thus the common parent is $e_3$. Equality in the log cosine estimate forces three equal successive angles, tracing the unique shorter arc from $b$ to $-c$. Hence both projections are fixed.

For each child, the blocking rays in its basis are then uniquely determined by the cross products with its two parents. The exact distinctness check shows that the two seeds, the split, the children and their blockers occupy 23 different rays. A larger equality case must contain them all.

The maximum concerns an immediate split and at most two forced steps per branch. A longer chain, an initial sequence of other inferences or further case distinctions falls outside this statement.

## 6. Comparison with a single forced step

The corresponding sharp cosine with at most **one** forced step in each branch is $1/\sqrt5$. For $a=0$ the bound holds immediately, so take $a>0$. The symmetric test gives $a^2+b_i^2+c_i^2+2ab_ic_i\le1$ on each branch. This also holds by Bessel's inequality for an immediate conflict, where $b_i c_i=0$. Summing over the splitting basis gives $5a^2+2\le3$.

For equality take $P=(1,0,0), Q=(1,2,0)$ and split on $(0,1,0)$ and $(1,0,\pm1)$. The first branch conflicts with $P$. On the other two use children $(1,1,\mp1)$ of $P,Q$ and their two cross products as before. Each child is perpendicular to its corresponding split member. Their squared lengths are three and their unnormalized dot products with the parents are one and three, so the child identity holds exactly. These coordinates are unnormalized.
