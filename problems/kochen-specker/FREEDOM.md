# How many independent numbers can a smaller example need?

**Theorem.** Suppose a real Kochen–Specker set on at most 30 rays is minimal under deletion of a ray. Use all perpendicular pairs and all bases. Fix **any** one of its bases as coordinate axes. Every ray can then be written with coordinates that are rational functions, with rational coefficients, of a short list of real numbers. These numbers must themselves satisfy a nonzero polynomial with integer coefficients.

| Number of bases | Numbers sufficient | Algebraically independent numbers at most |
|---|---:|---:|
| 11 | 8 | **7** |
| 12 | 9 | **8** |
| 13 | 10 | **9** |
| Any | 11 | **10** |

Fewer than eleven bases are [impossible](TEN.md). By algebraic independence we mean that no nonzero polynomial over the rationals vanishes on the numbers. The last column bounds the transcendence degree of the field of coordinate ratios after the frame has been fixed. The theorem does not give a bound on the degrees of the algebraic numbers needed. It leaves both the equations and the discrete choices of perpendicularities to be found.

The starting point is the [six-ray argument](https://github.com/bwesterb/ks/blob/26fef21816d937f5ee039c6dbfce62784afcdff6/robot-research/math-model/skeleton-general/034b-six-starting-rays.md) and the later bounds of [five](https://github.com/bwesterb/ks/blob/26fef21816d937f5ee039c6dbfce62784afcdff6/robot-research/math-model/skeleton-general/034e-five-starts-through-twelve-bases.md) and [four](https://github.com/bwesterb/ks/blob/26fef21816d937f5ee039c6dbfce62784afcdff6/robot-research/math-model/skeleton-general/034f-four-starts-at-eleven-bases.md) additional rays in some cases. We count **individual coordinates**. It pays to take a ray on a known plane whenever that one choice recovers three or more rays. A sign argument then saves another degree of freedom. Here is a proof using only small counts, the [angular estimates](FAN.md) and the ten-base theorem.

## 1. Why at least one polynomial must survive

Represent a line by any nonzero vector. If two neighbours are known, their cross product gives the ray. The only other operations we will need are the following, using new variables at every choice.

* A ray with no known neighbour costs two variables. Use a vector with one coordinate set to 1, and put the two variables in the other positions.
* A ray perpendicular to a known ray $p$ costs one variable. If $p_i\ne0$, write the other indices as $j,k$. Use $p\times(e_j+t e_k)$, exchanging $j,k$ if necessary. The images of $e_j,e_k$ under crossing with $p$ span $p^\perp$, so one of the two charts works.

Follow the choices for an actual representation. Now treat its inputs as indeterminates. Every constructed vector has polynomial entries and is nonzero at the actual inputs. For a diagonal sign matrix $D$ change each variable by the ratio of the signs at its variable coordinate and its fixed coordinate. In the one-variable case the ratio is $D_{kk}/D_{jj}$. Each resulting polynomial vector $v$ transforms into $Dv$ up to an overall sign. This holds for the starting vectors, and is preserved by crossing since

```math
             (Dx)\times(Dy)=(\det D)D(x\times y).
```


It follows that **the same monomial cannot occur in two different coordinates of one vector**. A monomial acquires one sign under substitution, whereas a sign change at just one of the two coordinate positions distinguishes them.

Order the monomials lexicographically by their exponent lists and give each ray the colour of the coordinate containing its largest monomial. If two rays have the same colour, their formal dot product cannot vanish identically. The product of their two largest monomials occurs exactly once and dominates everything else. If all required dot products were identically zero, this would be a proper three-colouring, and one colour class would yield a Kochen–Specker marking. Therefore some dot product is a nonzero polynomial vanishing at the actual inputs. This proves the drop from the middle to the last column.

This test also produces an explicit equation from any proposed reconstruction. Choose the first perpendicular pair with the same leading colour and take its dot product.

## 2. How to spend the variables

The graph is connected by minimality, every vertex belongs to a triangle and every degree is at least three. Two vertices cannot have two common neighbours, so four-cycles are forbidden. The three chosen axes already form a closed set, meaning that no other vertex has two known neighbours.

After every choice keep adjoining vertices with two known neighbours until the known set is closed. Call the unknown vertices with one known neighbour the **boundary**. All other unknown vertices are **interior** relative to the current step. A block consists of the vertex chosen and all the vertices obtained before the next choice.

First look for a boundary vertex whose choice would give a block of at least three vertices. If one exists, spend one variable. Otherwise spend two variables on an interior vertex giving a largest possible block, breaking ties in favour of completing a triangle if possible.

This procedure always adds at least three vertices. If every unknown vertex is on the boundary, each remaining component has minimum internal degree at least two. Starting any one of its vertices recovers the component. Otherwise there is an edge from a boundary vertex $x$ to an interior vertex $y$, by connectivity. Look at a triangle containing $x$.

* If the triangle contains a known vertex, start at $y$. Recover $x$ and then the third vertex of its triangle.
* If one of the two partners in the triangle is interior, start there. Recover $x$ and the other partner.
* If all three are on the boundary, one variable suffices.

In particular every two-variable block of size three completes a triangle. Just before any two-variable step, the boundary induces a matching and isolated vertices. An edge of that matching has no common unknown neighbour at that time. Otherwise a boundary start would have recovered at least three vertices.

## 3. How many edges a step can add

Write $f(d)$ for these upper bounds on edges of a graph on $d$ vertices without a four-cycle.

| $d$ |0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $f(d)$ |0|0|1|3|4|6|7|9|11|13|16|18|21|24|27|30|

Here is an elementary verification. At a vertex of maximum degree $D$, the neighbours induce at most a matching. Each of the remaining $r=d-1-D$ vertices has at most one contact with those neighbours. Thus the edge count is at most

```math
 \min\big(\lfloor dD/2\rfloor,\ D+\lfloor D/2\rfloor+r+f(r)\big).
```

For $D=4$ equality in the second expression is impossible if $f(r)$ forces a triangle on the remaining vertices. The three contacts of such a triangle must be distinct and no two can land in the same matched pair. To check when a triangle is forced, the number of two-edge paths in a triangle-free graph of this kind is at most $\binom r2-f(r)$ at equality. For fixed degree sum this path count is minimized by degrees as equal as possible, since it is the sum of the binomial coefficients of the degrees taken two at a time.

Three small degree cases complete the table. For a vertex in $b$ triangles, the sum of its neighbours' degrees is at most $d-1+2b$. Count the paths of length two starting there and the adjacent vertices. Only neighbours in triangles can occur in both counts. On seven vertices ten edges with maximum degree three would give six cubic vertices and one of degree two. Some cubic vertex would have only cubic neighbours, violating this bound. In a cubic graph on eight vertices every vertex would have to belong to one triangle, impossible by divisibility by three. In a 4-regular graph on fourteen vertices every vertex would have to belong to two triangles, again impossible.

### One or two variables

For a block of size $d$, let $e$ count its internal edges and $g$ its contacts with known vertices. These occupy $g$ different boundary vertices. The step contributes $e+g$ edges. One variable therefore contributes at most $d+f(d)$.

For two variables put $o=d-g$. We have $o\ge1$, and the block has at least one boundary vertex since otherwise adding its first vertex could recover no second vertex. Its boundary is a matching with isolates. For $o=1$ the new interior vertex can touch at most one end of each matched pair, so $e\le d-1$. Otherwise let $u$ count edges among the $o$ vertices, and let $L(o,2u)$ be the sum of $\binom{a}{2}$ over $o$ degrees $a$ as equal as possible with sum $2u$. The mixed edges number at most

```math
               g+\binom o2-L(o,2u).
```

Indeed a boundary vertex with $j$ interior neighbours accounts for $j\le1+\binom j2$ edges. The pairs so counted are distinct, and none can already have a common interior neighbour. This gives the following ceilings by taking the best value over $1\le o<d$ and $0\le u\le f(o)$, always imposing $e\le f(d)$.

| $d$ |3|4|5|6|7|8|9|10|11|12|13|14|15|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $e+g$ with two variables |4|6|9|11|14|17|19|22|25|28|32|35|39|

## 4. A lower bound from all directions

Let $n,T,M$ count vertices, triangles and edges. Put $E=M-3T$, the number of edges outside triangles. At a vertex let $k$ be the number of triangles there, $m$ the number of extra edges and $z$ the number of shared partners if $k\ge2$, zero otherwise. Shared means occurring in more than one triangle. Set $w=3T-n=\sum(k-1)$, let $s$ count shared vertices and $W=\frac12\sum z$. Private vertices need an extra edge. Hence $M\ge3T+\lceil(n-w)/2\rceil$.

We use the event and the function $A$ of [the circle calculation](FAN.md#2-a-circle-calculation). Put $q=m+z$ and $H(x)=A(2+x)$. Every random direction outside a null set incurs at least one event. Its probability at a vertex is at most $kH(q/k)$. Use the following upper allowances, in ten-thousandths.

* For $k=1$ allow $156m$. One competitor can split a unit gap most profitably at its midpoint. This costs $2F(1/2)-F(1)<0.0156$.
* For $k=2$ allow $156q+40(4-z)$. When $q\ge4$ use concavity, $H(0)=0$ and $H(2)<0.0312$. For $q\le3$ use the smaller of $2H(q/2)$ and $z(2F(1/2)-F(1))+mH(1)$. A partner can defeat the vertex only while it leads the other basis. One extra neighbour costs at most $H(1)$ by the [folded circle estimate](FAN.md#5-exact-verification-and-scope).
* For $k\ge3$ allow $156q+92k$. The tangent of $H$ at $4/5$ has slope less than $0.0156$ and intercept less than $0.0092$.

Sum the allowances. We can include the nonnegative term $40(2k-z)$ at higher multiplicities too. Their total multiplicity is at most $3(w-s)$, since $k\le3(k-2)$ for $k\ge3$. Thus

```math
 10000\le312(E+W)+80(s+w-W)+276(w-s).
```

If $w\le12$, replace $W$ by $f(s)$ and then $s$ by $w$. The expression increases since $f(s+1)-f(s)\ge1$ for $s\ge1$. If $s=0$, also $w=0$.

## 5. Putting the counts together

Start with the three edges of the frame. Partition $n-3$ into block sizes $d\ge3$, assign a cost of one or two to each block and add the corresponding ceilings. If the cost is at least nine, there are at least five blocks and no size exceeds 15. The following are upper bounds for $M$, maximized over these partitions.

| Variables spent at least | $n=26$ | 27 | 28 | 29 | 30 |
|---|---:|---:|---:|---:|---:|
|12|40|43|45|48|51|
|11|42|45|49|52|56|
|10|44|47|51|54|58|
|9|48|52|56|60|64|

Section 4 gives the opposing lower bounds.

| $T$ | $n=26$ | 27 | 28 | 29 | 30 |
|---|---:|---:|---:|---:|---:|
|11|55|57|59|61|62|
|12|52|54|56|58|60|
|13|46|50|53|55|57|
|14|47|48|49|50|53|
|15|49|50|51|52|53|
|16|50|51|52|53|54|

At higher $T$ the degree count alone suffices. The [partition checker](tools/freedomcheck.py) also checks all smaller $n$. The only outstanding combination is eleven bases on 30 rays with nine variables. Only two partitions reach 62 edges. Each has one large one-variable block and four two-variable blocks.

### A block of size 14 and smaller sizes 4, 3, 3, 3

The large block must have 27 internal edges and 14 contacts. Its maximum internal degree is four by the maximum-degree calculation of Section 3. Minimum degree is at least three since deleting a vertex leaves at most 24 edges. Thus twelve vertices have degree four and two have degree three. At least six of the twelve have only neighbours of degree four. The neighbour-degree count forces each of these six into two internal triangles. But $w=3$ allows at most three shared vertices.

### A block of size 15 and four threes

Call the large block $D$. Write $j=15-g$, where $g$ counts its earlier contacts. We need $e\ge28+j$, so $j\le2$. Each preceding step completed a triangle. The following short count uses the [largest-closure observation](https://github.com/bwesterb/ks/blob/26fef21816d937f5ee039c6dbfce62784afcdff6/robot-research/math-model/skeleton-general/034e-five-starts-through-twelve-bases.md).

Take the last earlier block $C$ that sent a contact to $D$. It exists after the initial frame, since at that frame the boundary consists only of planar rays, inducing a matching with no unknown common neighbour on an edge. A one-variable step would be unavailable if all contacts came from the frame. Immediately before $C$, split $D$ into the $x$ vertices contacted by $C$, the $y$ vertices contacted still earlier, and the $j$ others. Thus $x+y=15-j$. Call the first two sets $X,Y$. Vertices of $X$ and the $j$ others were interior at this time. No interior start could have added more than three vertices. In particular each has at most two neighbours in $Y$. Label every member of $X$ by its neighbour in $C$.

If $C$ is a triangle, edges within $X$ form a matching with isolates. Edges between different labels would give a four-cycle. If $Y$ has $l$ isolates it has $(y-l)/2$ edges. The number of edges across is at most both $2x$ and $2y+l$. Indeed a vertex in $Y$ can touch at most one vertex of each label. If paired within $Y$ it cannot touch a vertex bearing a boundary label, since starting that vertex recovers the label and both paired vertices. At least one label was on the boundary. Taking the average of the two bounds gives at most $3(x+y)/2$ edges within $X\cup Y$.

If $C$ is a path, its two edges and two earlier contacts were needed for the two recoveries. Its two boundary vertices must be adjacent, since it completes a triangle. Label the path $u,v,w$ in order with $u,v$ on the boundary. Starting a vertex labelled $u$ or $v$ recovers both, so it cannot touch $Y$. There are at most $y$ cross edges. Within $X$ we have the same-label matching and at most $x$ edges from label $u$ to label $w$, themselves a matching. Again the total inside $X\cup Y$ is at most $3(x+y)/2$.

This excludes $j=0,1$, since a single additional vertex can touch at most two members of $Y$ and at most one of each of the three labels. For $j=2$, we need $e=30$ and $M=62$. The graph inside $D$ is 4-regular by Section 3. The neighbour-degree bound puts every vertex in a triangle. There are five or six internal triangles since $w=3$.

Five would be disjoint. At most one edge can join any two disjoint triangles, so this permits only $15+10=25$ edges. With six triangles exactly three vertices belong to two, and the other twelve belong to one. The twelve remaining internal edges all have private endpoints within $D$, since the three shared vertices have used their whole degree. Each such edge must join disjoint triangles. If their triangles shared a ray, the edge and the three-edge path through that shared ray and a third member would form a four-cycle. Two contacts between disjoint triangles are impossible too, by a four-cycle or a second common normal. Exactly twelve pairs of triangles are disjoint. Every such pair must therefore use its one contact for a private edge. Two shared vertices cannot occur in a common triangle. Their respective other triangles would be disjoint and would already have that contact between shared vertices. All three excess incidences are now accounted for, so $W=0$ globally. But $E=62-33=29$, contradicting [the eleven-base inequality](FAN.md), which needs $E+W\ge32$.

This completes the count. Applying Section 1 gives the last column of the theorem.

## Reproduction

Run `python3 -B reproduce.py freedom`. The [first program](tools/freedom.py) computes the edge bounds from the maximum-degree argument, tightens some mixed-edge counts, and maximizes by successively adding blocks. The [second](tools/freedomcheck.py) uses the displayed edge bounds and lists integer partitions directly. They use different rigorous evaluations of the angular functions. See [the first calculation](CHECKS.md#check-freedom) and [the second calculation](CHECKS.md#check-freedomcheck).
