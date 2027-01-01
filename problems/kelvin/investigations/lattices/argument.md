# Which tilts preserve spacing, and what do they cost?

## Sites

Take fixed sites where the three coordinates are all even integers or all odd integers. Write
$O=(1,1,1)+2p$, with $p\in\mathbb Z^3$, for an odd triple.
At each $H_i=O-e_i$ put a **pair** of sites $H_i\pm v_i/2$.
Call the fixed sites cores and the two members of each pair tips. Here $e_i$ is a coordinate unit vector, $|v_i|=1$, and $v_i\cdot e_i=0$.
Each pair can choose its own direction. The spacing is the infimum of distances
between distinct labels. It is at most one because the two members of a pair
are one unit apart.

A pair of type $i$ chooses the axis of its larger absolute component.
Write $a\ge c\ge0$ for the two magnitudes. The closest even site to
a tip lies diagonally across the coordinate plane. Its squared distance is

$$
 C(a)=9/4-a-c,\qquad c=\sqrt{1-a^2}.
$$

The closest odd site is at squared distance $5/4$.

## A sharp spacing test

Let $a_*\in(\sqrt3/2,7/8)$ solve
$$
 C(a_*)=P(a_*),\qquad P(a)=3-2a-a^2/2,
 \qquad r_*=\sqrt{C(a_*)}.
$$
$C$ increases and $P$ decreases on $[1/\sqrt2,1]$.
Their endpoint signs on the stated bracket give existence and uniqueness.

**Proposition.** For $r_*<r\le1$, spacing at least $r$ is equivalent to both conditions below.

1. Every pair has $C(a)\ge r^2$.
2. The choices follow one global cycle, either $x\to y\to z\to x$ or its reverse.

In particular, at spacing one each pair can tilt independently from the
chosen axis through at most $\arcsin((5-\sqrt7)/8)$, about 17.11 degrees.

**Proof.** The first condition forces $a>a_*$. Ties are excluded.
Consider two centers of distinct types $i,j$ separated by
$\pm e_i\pm e_j$. Suppose they choose one another's axes.
With dominant magnitudes $a,b$ and smaller magnitudes $c,d$, choose
the two tips pointing into the separation along their dominant axes.
Their squared distance is at most
$$
 5/2-a-b+cd/2\le P(\min(a,b))<r_*^2.
$$
Thus this choice is impossible. Around each odd site choose one of
$O\pm e_i$ for each of the three types. Each resulting triangle must
carry a directed three-cycle. Changing one sign preserves its sense, since
the unchanged choices determine it. Adjacent odd sites share a pair center,
so the same sense holds everywhere.

Conversely, centers at distance at least two give tip distances at least one.
Among closer centers of different types the cycle pairs a dominant component
$a$ with a smaller component $d$ of the other pair. All tip distances
squared are at least $5/2-a-d-cb/2$. The inequality
$$
 a+cb/2\le\sqrt{1+b^2/4}\le b+1/4
$$
uses Cauchy–Schwarz and $b\ge5/6$. Hence the squared distance is
at least $9/4-d-b=C(b)$. The fixed sites and the partners already satisfy
the required spacing. This proves the equivalence.

**Sharpness.** Set $a=a_*$, $c=\sqrt{1-a^2}$,
$s=(-1)^{p_x+p_y}$, and use the three directions
$$
 (0,a,sc),\qquad (a,0,-sc),\qquad (0,1,0).
$$
This pattern repeats with 16 sites. The first two types choose each other.
For centers separated by $(\epsilon,\eta,0)$ with both signs of magnitude one,
the second center has sign $-\epsilon\eta s$ relative to the first sign $s$.
Thus the inward tips have opposite vertical components. Their squared distance is
$2(1-a/2)^2+c^2=P(a)$. Reversing either tip increases this distance.
For the other two type combinations the corresponding lower bounds are
$5/2-c-a/2$ and $3/2-c$, both above one since $c<1/2$.
The closest even site also realizes $r_*$. The quartic in
[spacing.py](spacing.py) comes from squaring
$\sqrt{1-a^2}=a+a^2/2-3/4$ on this bracket. The check isolates
$0.9411799906263919<r_*<0.9411799906263920$ and separately verifies
a rational example within $3\times10^{-16}$ of that spacing.

**Continuous change of cycle.** Any continuous change between the two
untilted cycles must pass through a tied pair. Its closest even site gives
spacing at most $\sqrt2-1/2$. Rotating all directions together by
$0\le\theta\le\pi/2$ attains this bound. Put $a=\cos\theta$,
$c=\sin\theta$. At neighboring pair centers the squared distances are
at least $5/2-a-c-ac/2\ge9/4-a-c$. This matches the required lower
bound from even sites.

## Area for uniform and alternating tilts

Suppose directions repeat with period $2\mathbb Z^3$, with a common
absolute tilt angle and spacing one. Permuting axes fixes the cycle.
Reflecting an axis reverses two tilt signs. These operations reduce the
directions to cyclic permutations of $(0,\cos\theta,\sin\theta)$, where
$\theta$ can have either sign. Set $t=\tan(\theta/2)$.
The spacing test gives $|t|<151/1000$.

There is also a 16-site pattern. At each center indexed by $p$, multiply
the sine component of all three directions by $(-1)^{p_x+p_y+p_z}$.
Translation by two along any coordinate reverses all tilt signs.

A power cell of a site $X_i$ with weight $h_i$ consists of points
where $|x-X_i|^2-h_i$ is least among all sites, including periodic copies.
Let $F(t)$ and $G(t)$ be the mean full areas in the equal-volume power
diagrams for the uniform and alternating patterns respectively. Both count
each physical wall twice.

**Computer-assisted proposition.** Throughout $|t|\le151/1000$
the constructed cells have unit volume, keep the A15 incidence, and satisfy
$$
 G(0)=F(0)>5.2969,\quad F(t)\ge F(0)+\tfrac32 t^2,\quad
 G(t)\ge F(0)+\tfrac78 t^2.
$$

**Verification.** In the uniform repeat [branch.cpp](branch.cpp) works
with an even core, an odd core and one tip. Cyclic permutation and inversion
give the other five tips. In the alternating repeat the even cores split into
two parities. All odd cores are equivalent, as are all twelve tips.
To see this, reflect one coordinate $k$. This toggles the parity of the
index of an odd core. At a pair center $H_i$ it toggles parity exactly when
$k\ne i$, preserving the alternating directions as unoriented lines.
Reflecting the dominant coordinate exchanges the two tip labels and
reflecting the smaller coordinate preserves the labels. Together with
cyclic permutation these reflections act transitively on the tips.

Give the tips weight zero and each core orbit its own weight. In coordinates
relative to the central site each neighbor at displacement $n$ gives the plane
$$
 n\cdot y\le (|n|^2+h_i-h_j)/2.
$$
The trial graph uses the triples found at $t=0$ with all core weights $1/100$.
It has 20 vertices at each core and 24 at the tip. The program recomputes
the vertices by three-plane intersection throughout every interval.

Only tips meet each core on the trial graph. Thus the vertices there
are affine functions of that core's weight. Each signed volume, the sum
of determinants over oriented face triangles divided by six, is cubic in
that weight. For each parameter interval the program verifies opposite
signs of volume minus one at the endpoints of $[-1/5,1/5]$, rounded
inward to the arithmetic grid. It checks positivity of the weight derivative
on the entire bracket, encloses the root by interval Newton steps, and
differentiates the equation twice implicitly. Once the diagram is verified,
all tip volumes are equal by symmetry and average one by subtraction.

The checker proves positive orientation for every face triangle and
strict slack at every vertex for all other planes initially within distance
$5/2$. Each site moves by at most $|t|$. All further neighbors therefore
stay at distance $d>2.18$. Their slack is positive because every tested
vertex has norm below $0.9$ and $d^2-1.8d-0.4>0$.
The site lies strictly inside, and its own translates bound the polyhedron.
Each tested vertex is simple and each of its three pairs of planes occurs
at a second tested vertex. Therefore all three edges lead to tested vertices.
The graph of a bounded convex polytope is connected, so this exhausts the
vertices and verifies the trial graph.

The weights are unique up to a common shift even on a finite cover.
For another equal-volume choice consider the sites of greatest weight
increase. Each of their cells contains its previous cell. A face with a
site of smaller increase would give a strict gain in volume, since near
the relative interior only the two cells compete. Thus maximality spreads
across the connected face graph.

For each face the program projects half the cyclic sum of consecutive
vertex cross products onto the outward unit normal. It propagates values
and first and second derivatives with integer interval endpoints divided
by $2^{36}$. The [8,192 intervals per pattern](branch.txt) give
$F''\ge218491827329/68719476736>3$ and
$G''\ge122682255209/68719476736>7/4$.
Translation gives $G(-t)=G(t)$. The derivative of $F$ also vanishes
at zero. Indeed, reflecting coordinates gives four
curves with the same area and the same two core weights. Their initial site
velocities sum to zero. Averaging the differentiated volume equations at zero
then forces both weight derivatives to vanish, since the individual weight
derivatives of core volume are positive. Averaging the area differentials
gives $F'(0)=0$. Integration yields the stated bound.

This argument covers flat power diagrams of equal absolute tilt in the
eight-site repeat and the specified 16-site alternation. The spacing test
alone gives no wall-area bound for arbitrary tilts, moving cores or curved films.
