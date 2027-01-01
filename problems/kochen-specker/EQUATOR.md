# Every plane must miss at least five bases below 31 rays

**Theorem.** Suppose a set of at most 30 distinct real lines through the origin in three dimensions admits no Kochen–Specker colouring. For every plane through the origin, at least five of its orthogonal triples have no member in that plane. Four suffice in the 31-ray example, for the plane $y=0$.

This strengthens the [four-base plane bound](https://github.com/bwesterb/ks/blob/17c461f790d28530be974c2177b9ee08725ea8e8/robot-research/notebook/22-colouring-rules.md#4-rules-on-triangles) in the size range relevant to minimality. It gives an exact minimum of 31 under the assumption that some plane misses at most four bases. The number of bases at the normal is unrestricted. It does not prove that every uncolourable set has such a plane.

The main argument is the [three-pair case](POLE.md), including its implication graph. This note treats the extra equatorial directions. Only small polynomials in three variables are needed. The [standalone verifier](tools/gap.cpp) calculates them from scratch.

## 1. Which extra directions matter?

Let the plane be the equator, with unit normal $v$. A generic frame about $v$ gives at least four bases avoiding the equator, whether or not $v$ belongs to the set. Suppose exactly four do.

The simultaneous-switch argument in [Section 1](POLE.md#1-why-the-four-bases-have-a-fixed-shape) shows that $v$ is a ray of the set. At each switch the frame must be a listed basis or the closed octants would give a colouring. Thus we have the 19 rays described there. Name the three unit horizontal directions $d_i$, the quarter turn $R$ and the squared heights $Z_i=z_i^2$. They satisfy

```math
 d_i\cdot d_j=-z_i z_j\quad(i\ne j),\qquad
 p_i=\frac{Z_i}{1+Z_i},\qquad \sum_i p_i=1,\quad 0<p_i\le1/2 .
```

If a height exceeds one, the marking with $v$ chosen already works.

Leave $v$ unmarked. Mark all unpaired equator rays. For an additional equator pair, say $e,Re$, we must choose one member. Every ray projecting onto the selected line belongs to a pair of slopes $t,-1/t$ on that line, after discarding rays in no basis. Indeed it can only belong to a basis meeting the equator. It cannot be one of the twelve anchors. When at least one of the two lines has no such pair, select an empty line. This eliminates all the choices associated to the other line. The remaining implication system is unchanged.

If both lines have pairs the cost is at least six new rays, the equatorial pair and two pairs of slopes. There is room for at most one such equator pair, since $19+2\cdot6=31$. If there is none, the three-pair proof applies. Assume there is exactly one, called $e,Re$.

This leaves at most nine rays to distribute among the six original horizontal lines and the two new ones, beyond the anchors. On each new line the number is positive and even. We can raise this budget to exactly nine by adding dummy capacity on an original line. This can only make the necessary conditions below weaker. There are 382 ways to distribute this capacity.

## 2. Four angular cuts, each with a complementary choice

Look at the four equator pairs modulo $90^\circ$. Number the original directions and choose the orientation of the horizontal plane so that in an interval of $90^\circ$ their representative lines and the new one occur in the order

```math
 d_0,\quad e,\quad Rd_1,\quad d_2.
```

Indeed the two original pairs at the ends of the gap containing the new pair can be labelled 0 and 1. Start at $d_0$ and turn toward the next of those pairs. The two other original directions are on opposite sides of $d_0$'s diameter. The original three lines in this quarter cannot all be the unrotated $d_i$, since their mutual dot products would have negative product. More explicitly, take

```math
 d_0=(1,0),\quad d_1=(-\sqrt{Z_0Z_1},\sqrt{1-Z_0Z_1}),\quad
 d_2=(-\sqrt{Z_0Z_2},-\sqrt{1-Z_0Z_2}).
```

The angles of $Rd_1$ and $d_2$ as lines in the first quarter satisfy the indicated order because $d_1\cdot d_2<0$. If the opposite ordering convention is needed, reflect the plane before choosing labels.

Slide the start of the quarter past successive lines. Each quarter gives four active lines on which the horizontal unit vectors can be oriented to have all mutual dot products positive. Label an original line 0 for $d_i$ and 1 for $Rd_i$, and the new line 0 for $e$ and 1 for $Re$. The first four choices are $0100,1100,1101,1001$. Turning another quarter complements all four bits. After complementing rows if necessary to display just one rotated original line, the choices are

| Rotated original index $k$ | New line $s$ | Active bits |
|---:|---:|:---:|
|0|1|1001|
|1|0|0100|
|2|0|0010|
|2|1|0011|

All four rows and their complements must fail to give a colouring. Complementation preserves all squared horizontal dot products and moves each capacity to the perpendicular line. In particular, when $k=2$ the new line can be chosen either way for either choice of the original three.

## 3. Checking a proposed budget

Use the [same implication variables and costs](POLE.md#3-an-implication-graph-replaces-the-colouring-search). The new line has no anchors, and all its non-equatorial rays occur in pairs. Every perpendicularity arrow increases the positive slope parameter. A path from $S_k$ to $L_k$ is still necessary. The only free arrows are the two-way equalities of anchor choices and the identification of the two names of an anchor variable at height one.

For each of the eight choices do the following. If the total capacity on the four active lines exceeds five, impose no condition for this choice. Otherwise a simple path can use at most two interior nonanchor variables between consecutive visits to anchor variables. Each would cost two rays. Test every segment of one to three arrows and every possible sequence of the four lines along that segment. The product condition is

```math
 t_{\rm start}^2=t_{\rm end}^2 \prod c_{ab}^2 ,
```

where $c_{ab}$ is the positive horizontal dot product at each step. Keep one charge per line, using the endpoint charges from [Section 4](POLE.md#4-how-many-extra-rays-does-a-path-cost). A path respecting all four capacities is necessary. Both directions of every free equality are included even when one direction decreases the slope.

The [verifier](tools/gap.cpp) starts at $S_k$ with four zero charges. It propagates along all enabled segments, keeping the four cumulative charges. A vector already dominated at that vertex by a cheaper one is unnecessary since all subsequent charges are nonnegative. After reaching $L_k$ it checks the possible vectors against the proposed capacity. For any retained budget this test must succeed on every choice to which the test applies.

## 4. One special allocation

When both new lines have four rays besides their equator rays, at most one extra ray is available on the original six lines. Here are two more necessary tests. They apply only to this allocation. Write

```math
 A=(d_2\cdot e)^2,\qquad g^2=A/Z_2,\qquad h^2=(1-A)/Z_2 .
```


**Contact test.** At least one of the following equalities must hold.

```math
 Z_2=1,\quad 2Z_2Z_i=1\ (i=0,1),\quad
 g=h,\quad g=1,\quad h=1,\quad gh=1. \tag{3}
```

To prove it, suppose none holds. Fix $e$ active and consider the two choices with $k=2$ and complementary original lines. The two anchors at index 2 of each choice must both have an external perpendicular contact on another active line. These are the first and last arrows of the necessary path. The forced variables are distinct as $Z_2\ne1$. They have no such contact with other active anchors, since that would require $2Z_2Z_i=1$. A single extra ray on the original six lines is active in only one choice and can contact at most one of that choice's opposite-height anchors.

Thus at least three of the four anchors must have contacts on $e$. Those contacts require slopes from $\{g,-g,h,-h\}$, one specific signed slope for each anchor. Without the four last equalities of (3), these are distinct, and no pair $t,-1/t$ can provide two. The two pairs on $e$ cannot suffice.

**Small height test.** Necessarily $Z_2\ge1/10$. Suppose $Z_2<1/10$. Among the complementary choices of the three original lines at $k=2$, take one with no extra ray on them. Of the new pair choose the line $f$ making the larger absolute horizontal dot product with the active line at index 2, thus at least $1/\sqrt{2}$. This is an allowed cut. There is no direct anchor contact out of $S_2$. A first arrow from it must reach a variable on $f$ of positive parameter

```math
 t\le\sqrt{2 Z_2}.
```

A next arrow must return to an original line. It requires a negative anchor there with height magnitude $z_i$, so $t=|h_i\cdot f|/z_i$, where $h_i$ is the active unit direction. For index 2 this ratio exceeds one. Each other active line makes an acute angle with the index-2 line whose sine is $z_i z_2$. Therefore its ratio is at least

```math
 \frac{\sqrt{1-Z_2}-\sqrt{Z_2}}{\sqrt 2}
   >\sqrt{2Z_2}.
```

The first inequality uses $z_i\le1$, the triangle inequality for angles and the choice of $f$. This prohibits the next arrow. A path ending at $L_2$ is impossible.

## 5. Exact verification over all angles

Use all six possible orders of $p_0,p_1,p_2$. Before permutation the descending fractions have the form

```math
 \frac1{12}(6-2xy,\ 6-3y+xy,\ 3y+xy),\qquad
 0\le x\le1,\quad 0<y\le1 .
```

This parametrizes the triangle with vertices $(6,6,0),(6,3,3),(4,4,4)$ divided by 12, with the zero component excluded. The loop tests the small-height case when the third fraction is the smallest and $y\le1/4$, which implies $Z_2\le1/11$.

The slope of $e$ is $r\sqrt{p_0p_1/p_2}$ with $0<r<1$, as follows from the gap between $d_0$ and $Rd_1$. The squared dot products $A_i=(d_i\cdot e)^2$ are

```math
 A_0=\frac{p_2}{p_2+r^2p_0p_1},\qquad
 A_1=Z_0 Z_1 A_0(1-r)^2,\qquad
 A_2=Z_0 Z_2 A_0(1+r p_1/p_2)^2 .
```

Rotating just one of the two lines replaces $A_i$ by $1-A_i$. Rotating both changes nothing. All necessary equations are now polynomial after clearing positive denominators.

The checker cancels factors of $y,r,1-r$, all nonzero in the domain. It bounds each polynomial over a box using the constant coefficient and the sum of its positive or negative nonconstant coefficients on rescaled unit intervals. To subdivide a variable it substitutes $X/2$ and $(1+X)/2$ and encloses the new coefficients by integer intervals with outward rounding. A possible zero enables the corresponding arrow. An uncertain height-one test waives the endpoint charge. If any budget survives, the checker subdivides again. The compile line below traps signed overflows. A leftover box produces a failure status.

~~~sh
c++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all tools/gap.cpp -o scratch/gapcheck
scratch/gapcheck
~~~

All six orders pass. The [replay](CHECKS.md#check-gapcheck) closes 1,562 boxes, with maximum depth 17.

There is a second implementation. [It builds the equations](src/pexport.py) from [separate rational expressions](src/poleextra.py) and the first parametrization in [the three-pair case](POLE.md), where the ordered $1-2p_i$ are $(xy,y,1)/(1+y+xy)$. Its [reader](src/pext.cpp) uses Bernstein coefficients and searches simple paths over the six named stops. At each step it encloses the two half-intervals by repeated midpoint averages. The files have to keep their prescribed names, whose last digit identifies the rank of $p_2$. When $p_2$ is the smallest it uses the small-height test at $y\le1/16$, since $p_2\le y$ then implies $Z_2\le1/15$. This calculation eliminates all budgets in [484 boxes](CHECKS.md#check-pxfinal).

~~~sh
python3 -B src/pexport.py 012 021 102 120 201 210
c++ -O3 -std=c++17 -DEXACT src/pext.cpp -o scratch/px3
scratch/px3 10 scratch/x012.txt scratch/x021.txt scratch/x102.txt scratch/x120.txt scratch/x201.txt scratch/x210.txt
~~~
