# A smaller system of quadratic equations for the coordinates

**Theorem.** Suppose $n\le31$ distinct rays in real three-dimensional space form a Kochen–Specker set which becomes colourable on deleting any ray. There is a basis one can use as coordinate axes so that the placement is described locally by quadratic equations over the rationals in at most **$n+5$** real variables. All the ray representatives in this description are polynomials of degree at most two.

Consequently the same labelled graph has arbitrarily close real placements whose projective coordinates lie together in a number field of degree at most

```math
                             3^{n+5}\le 3^{36}.
```

If the shape is isolated up to rotation, the degree bound applies to the original shape. A moving family need not have algebraic coordinates at every point.

The [earlier quadratic chart and degree argument](https://github.com/bwesterb/ks/blob/3ff7d75c86d19e4c1286535ecb9b76e94bfea406/robot-research/math-model/field-overview/074b-an-absolute-degree-bound.md) gives $n+6$ variables. We use its frame, angular count and final algebraic argument. Two changes make it possible to save a variable. We sometimes spend an extra variable to use **both** slopes of a pair. We also count an independent ray twice when its horizontal contact fixes another coordinate. The size of this field bound still makes direct enumeration of number fields unattractive.

## 1. The frame and the variables

Use all perpendicularities and all geometric bases. Every ray belongs to a basis and has degree at least three, since otherwise it could be restored after deletion. Write $d(x)$ for the number of perpendicular neighbours. Call a ray **private** if it occurs in just one basis and **shared** otherwise. A ray with no neighbours outside its bases must have at least two shared partners. Indeed, if it has only one, delete the private partner in that same basis. With none, delete any partner. Colour the rest. If the shared partner is marked, restore the deleted ray unmarked. Otherwise mark the original ray and clear its partners. Any cleared mark was private, so all bases are met.

Choose a basis $B$ as the three axes. Excluding the axes, call rays in coordinate planes **plane rays** and all others **interior rays**. Let $h,m$ be their respective numbers. Let $r$ be the number of perpendicular pairs of plane rays. Each pair lies in one coordinate plane and forms a basis with the axis normal to it. The pairs are disjoint, and

```math
              h=\sum_{x\in B}(d(x)-2),\qquad m=n-3-h.
```

Each plane ray has an interior neighbour, and an unpaired one has at least two. Each interior ray has an interior neighbour, since two plane rays in one basis would force the third member to be an axis.

Call one coordinate $i$ vertical. We may choose which. A plane ray with coordinate $i$ zero is horizontal. For the plane rays use one slope for each singleton and one per perpendicular pair. In the other two planes choose the member of a pair having more interior neighbours, breaking ties freely. Use that member and all singletons as follows.

* Give each chosen ray the two entries $(t,1)$ on its support with coordinate $i$ first. Its mate gets $(1,-t)$.
* Optionally use **both** members. Write $(t,1),(t',1)$ and impose $tt'=-1$. Count one extra variable for each such pair. Denote this extra count by $q$.

Let $f$ count all incidences of the chosen rays with interior neighbours, including both members when so specified. Let $W$ consist of the interior rays with none of these incidences. An interior has at most one neighbour in each coordinate plane, determined by projection. Thus $|W|\ge m-f$, with one extra for each overlap of the two incidence lists.

Choose any independent set $S\subseteq W$, meaning a set with no perpendicular pair. Give each of its members weight one plus one more if it has a horizontal neighbour. Write $w(S)$ for the sum of the weights.

1. At each interior outside $S$, set coordinate $i$ to one. Each of the $f$ incidences sets a different coordinate to $-t$ for the corresponding slope.
2. At a member of $S$, normalise one of its two horizontal coordinates to one. If it has a horizontal neighbour, choose the position so the remaining horizontal coordinate is a signed slope. Indeed each horizontal pair has entries $(t,1),(1,-t)$ on its support. A horizontal singleton works the same way.
3. Solve for coordinate $i$ using one interior neighbour. That neighbour is outside $S$ and has coordinate $i$ equal to one, so the answer has degree at most two. In every remaining perpendicularity equation this new quadratic has a constant coefficient, since every neighbour of the member of $S$ has coordinate $i$ equal to zero or one.

The resulting equations are quadratic or simpler and the variable count is

```math
 N=h-r+q+2m-f-w(S)
   =n-3-r +m-\big(f-q+w(S)\big).                                  \tag{1}
```

All the choices of normalisation are valid near the given placement. Keep the perpendicularity equation for every edge. Distinctness and the absence of extra edges hold in an open neighbourhood.

## 2. How many variables can we save?

Write $\eta=1-1/\sqrt2$. A random open cap of radius $45^\circ$ on the space of lines contains each line with probability $\eta$ and contains no perpendicular pair. This follows from uniformity of the absolute height on the unit sphere. Consequently some independent subset of any collection of total weight $s$ has weight at least $\lceil\eta s\rceil$.

With no extra variables and unit weights we get

```math
                 N\le n-3-r+\lfloor(m-f)/\sqrt2\rfloor.
```

It suffices to meet the following target, by (1).

```math
                        f-q+w(S)\ge m-r-8.                          \tag{2}
```

For numerical checks below use the largest possible $m=28-h$. A missing interior lowers the required saving by one and any stated cap guarantee by at most one. More explicitly, a bound using $\lceil\eta(m-b)\rceil$ holds for all smaller $m$ once it suffices at the maximum, since $m-\lceil\eta(m-b)\rceil$ is nondecreasing. This also covers a cap used after first selecting a particular ray.

Before deciding the vertical axis, count in each plane all the incidences obtainable by the single-slope choice there. The sum is at least $2h-3r$. Indeed the $h-2r$ singletons give two each and the $r$ pairs at least one each. Use the best two planes, giving $f\ge 2(2h-3r)/3$. For $h\ge8$,

```math
       h+f+\sqrt2 r\ \ge\ (4/3+1/\sqrt2)h>28-9\sqrt2 .
```

This gives $N\le n+5$. For $h=7$ and $r=0,1,2$, respectively, we get $f\ge10,8,6$, again enough.

### Seven plane rays and three pairs

There is one singleton. Suppose first that two pairs are in the same plane. The multiplicities of the axes are $3,2,1$ in some order. Indeed a multiplicity of four together with the singleton would leave another axis of degree two. The singleton must be at the private axis. The axis of multiplicity three has no extra neighbour and has only one shared partner in $B$. It therefore has a shared partner in another basis. Its plane yields at least three incidences, and the singleton gives two more. With $m\le21,r=3$, five incidences suffice.

Otherwise there is a pair in each plane. The plane with the singleton yields at least three incidences, and each of the others at least one. If the best two sum to five or more we are done. Assume the counts are $3,1,1$. The singleton has two interior neighbours and these are perpendicular since it must occur in a basis. Every paired plane ray has just one interior neighbour, so we can choose either member of each pair.

Use one of the two small planes as the horizontal one. Its two contacts with interiors are on distinct, nonperpendicular rays. Indeed their projections in that plane are perpendicular, and both vertical components are nonzero. At least one of these contacts is outside the singleton's two neighbours. Choose the other two pairs to avoid that contact. This is possible since a ray cannot touch both members of a perpendicular pair of plane rays. We have $f=4$, and $W$ has weight at least $m-4+1$. At $m=21$ this gives six units of independent weight, as required by (2).

## 3. The graph of bases with at most six plane rays per frame

It remains to treat the case $h\le6$ at every basis. No ray occurs three times. Otherwise its degree is at least six, forcing the degree to be exactly six with all partners of degree three. It has no extra neighbour and no shared partner, which was ruled out at the start.

Make a graph on the bases, joining those sharing a ray. Every shared ray now occurs twice, so it gives one edge. Let $\ell,a,b,c$ count the bases of degrees zero, one, two, three, respectively. Call a degree-one basis a leaf. For a basis its degree in this graph is $r$. Put

```math
                   u=\sum_B(6-h(B)).
```

Assume no choice attains (2). We will prove

```math
                        3c-a-u\le 2\quad\text{if }n=31,
          \qquad 3c-a-u\le 4\quad\text{if }n\le30.                  \tag{3}
```


Consider a degree-three basis $B$. All its rays have degree four, with no extra neighbours, and $h(B)=6$. Each neighbouring basis contributes a pair of plane rays. If their interior neighbour counts are $p\ge q'$, then these numbers are their degrees minus two. The neighbouring basis has $h=2+p+q'$, so $p+q'\le4$. Two observations will be useful.

* A neighbour with $h=6$ offers three net units of saving if its plane is used. For $(3,1)$ use just the first member. For $(2,2)$ take both slopes, gaining four incidences at the cost of one variable.
* A non-leaf neighbour with $h<6$ must have degree two in the graph of bases and $h=5$. Its counts are $(2,1)$. The plane ray providing two contacts is shared and has degree four, so its two interior neighbours are the two members of its other basis. Call this perpendicular pair of interior rays $P_i$ for plane $i$.

Two neighbours with $h=6$ would suffice. Use both planes. For $q=0,1,2$ the incidence counts $f$ are $6,7,8$. At $m=22$ all three cases leave at least 14 eligible rays, giving independent weight at least five. This reaches (2).

### Every degree-three basis has a leaf neighbour

Suppose all three neighbours are non-leaves. If just one has $h=6$, name its plane $A$ and the other two $B',C'$. The latter supply perpendicular pairs $P_{B'},P_{C'}$. There is an endpoint of one of these pairs which lies neither in the other pair nor among the selected contacts of $A$.

To see this, each pair has at most one member contacting the plane rays of $A$. Two contacts with the same plane ray would give two different common perpendiculars. Contacts with perpendicular plane rays would give perpendicular projections, impossible for perpendicular interiors. Thus the claim holds if the pairs are disjoint. They cannot have both endpoints in common. Suppose they share a ray $w$, taken of unit length. Name their other members $y,z$. Representatives are

```math
                 y=e_{B'}-w_{B'}w,\qquad z=e_{C'}-w_{C'}w .
```

Indeed the respective plane normals in the two bases are the common perpendiculars of $w$ and the corresponding axes. The projections of $y,z$ in plane $A$ have dot product $-w_{B'}w_{C'}(1+w_A^2)\ne0$. So they cannot touch different members of the perpendicular pair in plane $A$. Nor can both touch the same member, since their common perpendicular is $w$. This proves the claim.

Use the plane of the unblocked endpoint as the horizontal one. Select that endpoint in $S$, saving two. Its degree is at most five because it shares a basis with a degree-four ray. It and its neighbours remove at most five members of $W$, since one neighbour is horizontal. Here $f=5$ or 6 and $f-q=5$. At $m=22$ at least eleven members of $W$ remain, giving four more units. The total is at least eleven, enough.

If none of the three neighbours has $h=6$, there are three pairs $P_i$. A member of some pair belongs to neither other pair. Otherwise the three distinct pairs would form a triangle, giving a second common perpendicular to the endpoints of each pair. We can take such a member of degree at most four. If its degree is five, the other member must have degree three because their basis also contains a degree-four ray. That other member is private and therefore belongs to neither other pair.

Make this pair's plane horizontal and use that member in $S$. Now $f=4$ and at $m=22$ at least 14 members remain after removing at most four from $W$. They give five units in addition to the two from the selected member. This again reaches eleven. A leaf neighbour is necessary.

### Counting the leaves

Every leaf adjacent to a degree-three basis has $h\le5$. Otherwise its shared axis has no extra neighbour, so in the frame of the leaf the two private axes account for four singleton plane rays. These give at least eight incidences in their two planes. With $m\le22,r=1$, this already suffices by the cap bound.

Count $a+u$ around each of the $c$ degree-three bases. Each adjacent leaf contributes $1+(6-h)$, at least two, and cannot be charged twice. Two leaves suffice for a contribution of at least three, as does a single leaf with $h\le4$. If there is just one leaf and it has $h=5$, at least one of the two remaining neighbours has $h<6$ since two with $h=6$ suffice. It is a degree-two basis with $h=5$. Charge half its unit of $u$ to the degree-three basis. It can be used at most twice.

It follows that $3c-a-u\le \min(\lfloor c/2\rfloor,b)$. Also $a\ge c$ and

```math
              2n=6\ell+5a+4b+3c\ \ge\ 8c+4b.
```

Thus $c\le7$, enough for the second part of (3). If $n=31$ and the integer $3c-a-u$ exceeds two, we need $c\ge6,b\ge3$. At $c=a=6,b=3,\ell=0$ the right hand count for $2n$ is 60. Any increase compatible with $a\ge c$ adds at least four. It cannot equal 62. This proves (3).

## 4. The angular contradiction

Pick a uniform random direction and rank the rays by absolute projection. First select all shared rays winning some basis, then select the private winners of the bases still missed. This meets every basis. A conflict must occur. It is either an extra pair, outside all bases, or two shared partners. Charge the lower-ranked member.

The chance of winning one basis and losing to a specified perpendicular ray is at most $A=0.015553$. The two partners cut the circle of lines into two gaps of length one in quarter turns. The extra competitor splits a gap, increasing the covered probability by at most $2F(1/2)-F(1)<A$ by [concavity](FAN.md#2-a-circle-calculation) and the [interval calculation](tools/fan.py).

A private ray of extra degree $e$ costs $Ae$. A shared ray with $z$ shared partners costs at most $A(2e+z)$, since it cannot lose to a partner and win their common basis. There are $(a+2b+3c)/2$ shared rays, and $\sum z=2b+6c$. Each shared ray contributes $4+2e$ to the sum of $h$, and each private ray contributes $e$. The union bound gives

```math
  1\le A\left(\sum h-2(a+b)\right)
        = A(2n+3c-a-u)\le64A<1 .
```

This proves the variable bound.

## 5. Passing to number fields

Here is the algebraic step of the [earlier argument](https://github.com/bwesterb/ks/blob/3ff7d75c86d19e4c1286535ecb9b76e94bfea406/robot-research/math-model/field-overview/074b-an-absolute-degree-bound.md). It also applies when a real solution lies on a positive-dimensional complex component.

For quadratic equations $p_j(x)=0$ in $N$ variables let $a$ be the given real solution. Choose rational $b$ close to it. For $u>0$ minimise

```math
                   \sum_i(x_i-b_i)^4+u\sum_j p_j(x)^2 .
```

Minimisers exist by growth at infinity. Comparison with $a$ keeps them within $\|a-b\|_4$ of $b$. Along a sequence with $u$ tending to infinity a subsequence converges to a real common zero as close to $a$ as desired.

Over the rational function field $\mathbb Q(u)$ the quotient by the first derivatives has dimension at most $3^N$. Indeed, in each degree, replace every monomial divisible by a cube $x_i^3$ by the product obtained by replacing one such cube by the leading cubic part of the corresponding derivative divided by four. Keep the other monomials. This is a basis change because its determinant at $u=0$ is one. Modulo the derivatives, the changed monomials reduce to smaller degree. The monomials with each exponent at most two therefore span.

Every rational linear form in the coordinates satisfies a polynomial of degree at most $3^N$ in that quotient. Clear denominators to obtain an identity modulo the derivatives over $\mathbb Q[u,x]$. Divide by the highest power of $u$ in the polynomial and take the limit at the minimisers. Its leading coefficient as a polynomial in $u$ gives a nonzero polynomial vanishing on the limiting value of the linear form. Hence all coordinates are algebraic. A rational linear form separates the finitely many field embeddings in characteristic zero, so the same degree bound holds for their joint field. Substitution in the ray representatives needs no further extension.

The [finite checks](tools/quadratic.py) test the count inequalities and build these coordinate charts on actual integer rays. Run `python3 -B reproduce.py quadratic`. In the [31-ray tests](CHECKS.md#check-quadratic) every one of 102 charts recovers every ray and keeps each edge equation at degree at most two. The smallest tested chart uses thirteen variables. These tests supplement the argument above.
