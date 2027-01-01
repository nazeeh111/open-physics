# Four bases beyond a plane

Here is a geometric situation in which the answer is exactly 31, without a hypothesis on the field of the coordinates.

Choose a ray $v$ of the set. Call its perpendicular plane the equator. Count how many orthogonal triples contain $v$, and how many avoid the equator altogether. All perpendicular pairs in the set must be respected.

**Theorem.** If $v$ belongs to three bases and exactly four bases avoid its equator, an uncolourable set has at least 31 rays. The Conway–Kochen example attains this with $v=(0,1,0)$ in [these coordinates](cert/upper.json).

The number four is the smallest the [octant argument](TEN.md) permits. A double occurrence at $v$ would already rule out equality by the [projection argument](COVER.md). The three bases here are the first case in which equality is possible.

The proof below replaces a search over graphs with a small calculation about three heights. Two exact checks use different variables and different ways of bounding polynomials. The [first verifier](tools/pole_check.py) subdivides a square 25 times, into 26 boxes. It takes only Python's standard library. The [second calculation](src/pole.py) uses a different square and 22 boxes.

## 1. Why the four bases have a fixed shape

View the rays along $v$. Turn each non-equatorial ray other than $v$ upwards so its vertical component is positive. Its projection onto the equator points in a definite direction on a circle. The three directions in a basis avoiding the equator are distinct. Any two are more than $90^\circ$ apart, since their horizontal dot product must cancel their positive vertical product. None can be opposite, as the third has to be more than $90^\circ$ from both.

Turn a perpendicular coordinate frame around $v$. Away from the finitely many seam angles, each of the four bases uses three different quadrants of the equator and misses one. Each quadrant has to be missed by a different basis. Otherwise its two opposite closed octants, with the axes removed, give a colouring. The frame can be taken to avoid the finitely many positions where it is a listed basis.

Here is the boundary argument. A repeated missed quadrant would leave one represented in all four triples. Choose this quadrant and mark rays in the corresponding closed octant and its opposite, omitting the axes. Any two chosen representatives in the closed octant share a coordinate on which both are nonzero. Their dot product is positive. In a triple with a coordinate axis, the other two members divide the four choices between them, unless the entire triple is the coordinate frame. In a triple meeting a coordinate plane away from the axes, the planar ray accounts for two choices and the other two members have no zero coordinate. They belong to distinct choices by independence and account for the remaining two. Thus the marking would be a colouring.

Consider a direction from one of the four bases. At the instant it crosses a seam, the basis changes which quadrant it misses. No two directions of the same basis cross together. All changes go one step in the same cyclic direction, because each crossing vacates the quadrant just left and enters the vacant one. The four missed quadrants have to be distinct both before and after the event. Hence **all four bases switch together**. Moreover, at that instant the frame must be a listed basis. Otherwise each of the four bases meets a coordinate plane, as does every other basis, and every closed octant choice succeeds.

Thus the three directions modulo $90^\circ$ are common to all four bases and determine three perpendicular pairs of equator rays. For this conclusion the number of bases through $v$ could be larger than three.

Let $d_0,d_1,d_2$ be the three unit horizontal directions of one of the bases and $R$ a quarter turn. Its rays have representatives $d_i+z_i v$ with $z_i>0$, taking $v$ to be unit. We have

```math
 d_i\cdot d_j=-z_i z_j\quad(i\ne j),\qquad
 \sum_i\frac{z_i^2}{1+z_i^2}=1.
```

The second equation resolves the squared vertical component in this orthogonal basis.

For completeness, in any of the four bases the three projected *lines* must be either the three lines of the $d_i$ or the three lines of the $Rd_i$. Indeed, rotating just one of the $d_i$ by a quarter turn makes its two dot products with the others have opposite signs. The two other directions are on opposite sides of its diameter, since the three directions have all three consecutive gaps less than $180^\circ$. The product of all three dot products becomes positive. Reversing any signs cannot change that product, while the directions of a basis must give a negative product. Turning two is equivalent, on lines, to turning the remaining one in the opposite direction.

On each of the two possible line triples the three pair products determine the heights up to a simultaneous sign. The four bases are therefore exactly

```math
 \{d_i+z_i v\}_{i=0}^2,\quad
 \{d_i-z_i v\}_{i=0}^2,\quad
 \{Rd_i+z_i v\}_{i=0}^2,\quad
 \{Rd_i-z_i v\}_{i=0}^2.
```

We already have 19 distinct rays, consisting of $v$, the six equator rays, and these twelve rays. Call the twelve the anchors.

## 2. The remaining choices live on three lines at a time

We can assume $z_i\le1$ for every $i$. Otherwise mark $v$ and every non-equatorial ray whose vertical component is longer than its horizontal component. They are pairwise nonperpendicular. This hits all four bases. Every other basis that avoids $v$ has one equatorial member. Its other two rays have the same horizontal line and reciprocal absolute slopes. The strict rule hits it except in a tie at slope magnitude 1. Each such tied pair can be handled by marking either member. Two marked tie rays on different horizontal lines cannot be perpendicular, and on one line there is just one tied pair.

Discard any rays outside all bases, which can always be left unmarked. Now leave $v$ unmarked. Mark one equator ray in each of the three perpendicular pairs. Mark all unpaired equator rays too. These choices are independent. An off-equator ray can be marked only if its horizontal direction is not perpendicular to a marked equator ray.

Every other basis meeting the equator has the form

```math
 \{\,w,\ h+t v,\ h-v/t\,\},
```

where $w$ is an equator ray, $h$ is a horizontal unit vector perpendicular to it, and $t\ne0$. A marked $w$ takes care of the entire basis, so the only horizontal lines on which we still have to make choices are the three marked lines. This step uses the hypothesis of three bases through $v$.

Choosing all $d_i$, or all $Rd_i$, kills two anchor bases. Consider the six remaining choices. In each there is an index $k$ for which the line comes from one of the triples and the other two lines come from the other triple. The two choices for each $k$ are complementary. After a common quarter turn if needed, write the active lines as

```math
 d_i,\ d_j,\ Rd_k,\qquad \{i,j,k\}=\{0,1,2\}.
```

Orient their unit horizontal vectors $h_i,h_j,h_k$ so that all three mutual dot products are positive. This is possible by the preceding sign argument. The two $d$'s had a negative dot product so exactly one of those two signs changes.

Put $Z_i=z_i^2$. For $a\ne b$ write $c_{ab}=h_a\cdot h_b$. Then $0<c_{ab}<1$ and

```math
 c_{ab}^2=\begin{cases}1-Z_a Z_b&k\in\{a,b\},\\Z_a Z_b&k\notin\{a,b\}.\end{cases} \tag{1}
```


## 3. An implication graph replaces the colouring search

For each active line $a$, group the rays into pairs by positive slope $t$. The pair consists of the positive ray $h_a+t v$ and the negative ray $h_a-v/t$. When both are present exactly one has to be marked. When just one is present it is an anchor, and can be marked or omitted. Represent both situations by a Boolean variable $P(a,t)$. A present positive ray is marked when this variable is true and a present negative one when it is false. An absent ray is never marked.

The following directed edges are implications from a true variable to a true variable.

* Two rays on different lines can conflict only if one is positive and one negative. A present positive ray of slope $t$ on $a$ conflicts with the present negative ray of slope $-1/s$ on $b$ precisely when $t=c_{ab}s$. Put an arrow $(a,t)\to(b,s)$. These arrows strictly increase the slope parameter.
* Write $S_a=(a,z_a)$ and $L_a=(a,1/z_a)$. One variable may serve both if $z_a=1$. The two anchor bases with two surviving rays require $S_i=L_j$ and $S_j=L_i$ as truth values. In fact one of the two horizontal signs on these lines was reversed. One basis needs exactly one of the positive anchor on $i$ and the negative anchor on $j$. Encode each equality by both directed arrows.
* The two anchor bases with a single survivor require $S_k$ true and $L_k$ false.

All constraints have now been accounted for. They have a solution unless there is a directed path from $S_k$ to $L_k$. To see this, mark precisely the variables reachable from $S_k$ as true. Thus, if the system is uncolourable, a path is needed for every one of the six choices.

## 4. How many extra rays does a path cost?

Assume at most 30 rays. There are at most eleven beyond the first 19. Take a simple path, with no repeated variable. Use the six names $S_a,L_a$ as stops on it. Coincident names can be joined by free arrows. Between consecutive stops, apart from the free equalities, the path follows a sequence of lines $a_0,\ldots,a_l$ with consecutive lines different. Its starting and ending positive slope parameters $s,t$ must satisfy

```math
 s^2=t^2\prod_{r=0}^{l-1} c_{a_r a_{r+1}}^2 . \tag{2}
```


Each interior variable of this segment uses two additional rays on its line. It requires the negative ray to enter and the positive ray to leave. Neither is an anchor. An arrow leaving an $L_a$ uses one extra positive ray when $z_a<1$, and an arrow entering an $S_a$ uses one extra negative ray under the same condition. These charges refer to the actual perpendicularity arrows only. No ray is charged twice because its sign and its line identify a unique variable and the path is simple. The free equalities cost nothing. Summing the charges over a path yields a lower bound on the number of additional rays on its three lines.

For a fixed $k$ the two complementary choices activate disjoint sets of lines. The two paths together cost at most eleven. The cheaper path therefore costs at most five. If for some $k$ the minimum possible cost is at least four, its more expensive partner must cost at most seven. A segment of a path costing at most seven has at most three interior variables, hence $l\le4$.

## 5. A small exact calculation

Put $p_i=Z_i/(1+Z_i)$. Order the indices so that $p_0\ge p_1\ge p_2>0$. They sum to one and none exceeds $1/2$. The numbers $1-2p_i$ are nonnegative, in increasing order and sum to one. Thus we can write them as

```math
 \frac{uv,\ v,\ 1}{1+v+uv},
 \qquad 0\le u\le1,\quad 0<v\le1 .
```

Here the scalar $v$ in this formula is a parameter of the square, distinct from the pole ray. The strictly positive second entry follows from $p_2>0$.

For each of the three choices of $k$ generate all segments of length 1 to 4. Use (1) and (2) to form a polynomial equality in the two parameters by clearing positive denominators. Factors of the second parameter can be removed. On a rectangle discard an arrow only when its necessary equality is impossible throughout. Give an endpoint the smaller charge of zero whenever equality of $S_a$ and $L_a$ has not been ruled out. This enlarged graph can only make the required paths cheaper.

The [checker](tools/pole_check.py) applies two tests.

1. For every $k$ a path of cost at most five must exist. This discards 24 rectangles.
2. For every $k$ with minimum cost $d_k\ge4$, enumerate the paths up to cost $11-d_k$. For each index $i$ take the minimum charge on line $i$ over these paths. The same lower bound applies on both perpendicular lines at index $i$, by considering the two complementary choices for this $k$. Take the largest such lower bound over $k$ for each $i$. Twice their sum cannot exceed eleven. This discards the last two rectangles.

To test a polynomial on a rectangle, send the rectangle to the unit square and clear powers of two. Bound every nonconstant monomial between zero and one. A positive lower bound or negative upper bound certifies nonvanishing. All operations use integers. More subdivision is possible whenever a bound fails. All 26 rectangles are covered at depth at most eight. The [check log](CHECKS.md#check-pole-check) and the [separate computation](CHECKS.md#check-pole-recompute) give the totals.

The second calculation uses $\delta_i=1-2p_i$ and

```math
 x=\frac{2\delta_0}{\delta_0+\delta_1},\qquad y=\delta_0+2\delta_1.
```

Ordering gives $0\le x\le1$ and $0<y\le1$. It bounds polynomials using Bernstein coefficients and collects charge vectors by closing a reachability relation. A separate [positive control](tools/pole_example.py) checks the 31-ray example. Its fractions are $1/2,1/3,1/6$. For the last index the two choices each require at least six additional rays.

~~~sh
python3 -B tools/pole_check.py
python3 -B src/pole.py
python3 -B tools/pole_example.py
~~~

The argument does not require the rest of the graph to have any symmetry. Its current limit is the use of exactly three bases at the pole. A fourth pair of equator rays can provide extra choices and conflicts that need separate treatment.
