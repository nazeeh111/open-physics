# Can defects in three directions help?

We changed the Weaire–Phelan site pattern by removing whole lines of sites and moving lines to new positions. We tested **every arrangement of mutually disjoint straight coordinate lines through the cubic lattice**, including aperiodic arrangements. We constructed equal volumes exactly. We also allowed every wall inside each cube to change, subject to a condition near the cube faces.

**None of these tests beats 5.28833.** In the explicit construction the cheapest local pattern is the A15 pattern. Even with arbitrary new walls, retaining the reference labels on the cube faces forces mean full area at least **5.290519**. A separate estimate allows small changes to those labels. These restrictions matter. A well-relaxed foam can have different boundary data. The results give no new unrestricted lower bound for Kelvin's problem.

## What the bounds say

Throughout, a partition uses finitely or countably many measurable labels covering space almost everywhere, with pairwise overlaps of measure zero. This convention also applies to statements without individual volume constraints. Summed relative perimeters are taken in the sense of BV.

Count both sides of every physical wall, using the sum of relative perimeters in an open box divided by its volume. Use a box of $L^3$ unit grid cubes. Let $p$ be the fraction of those cubes whose pattern differs from A15 up to a cube symmetry.

| Class | Lower bound for mean full area |
| --- | --- |
| Explicit volume-corrected construction | $5.296950417246 + 0.09997p - 6/L$ |
| Arbitrary interiors with the reference traces on grid faces | $5.290519 + 0.026803p - 6/L$ |
| Arbitrary interiors with boundary-layer disagreement $D$ as defined below | $5.289451 + 0.024875p - 50000D - 6/L$ |

The trace of a label on a face describes which region occupies the space immediately inside that face. The two sides can have different traces. For the last row, use a layer of thickness $1/12500$ inside the boundary of each grid cube. Count the volume in these layers where the competitor and the constructed reference have different labels, once per point, and divide by the **whole box volume**. This is $D$. If its upper limit is at most $2\times10^{-8}$, the limiting lower bound is at least **5.288451**. The competitor may change neighbors, introduce new labels, disconnect regions and change the geometry arbitrarily away from these layers. Fix a consistent identification of the reference labels with distinct competitor labels, adjoining empty labels as necessary.

The last two bounds do not need a volume constraint on the competitor. They apply in particular to equal-volume partitions. All three estimates hold without a period. For a periodic calculation including the walls across the repeated boundary, omit $6/L$. For expanding boxes the boundary term vanishes. The analogous conclusion on balls follows by using the grid cubes wholly inside the ball and losing only a boundary layer of bounded thickness.

## Reproduce the calculation

Run from this directory with Python 3.11 or newer and assertions enabled.

```sh
python3 -B certify.py
```

The [checker](certify.py) uses the standard library, the [geometry routines](cubes.py) and a [table of integer vectors](fluxes.json). It checks 108 matchings in ten symmetry classes. It reports area bounds in trillionths. Divide by $10^{12}$ to obtain full areas. Each block of vectors has a common denominator of 10,000,002. The first entry of each record specifies whether to split the face cones. The arithmetic checks do not assume that a numerical optimization found the best vectors.

An optional [cross-check](crosscheck.py) uses SciPy to clip all 108 power diagrams directly, compares the volumes and flat areas against the rational calculation, tests all label transitions on the 748 auxiliary internal facets, and checks rejection of ten damaged records. It tests the geometry in floating point. The optional scripts use NumPy and SciPy as in the [project requirements](../../requirements.txt).

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B crosscheck.py
```

To search for the vectors again, use a fresh output path.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B dual.py candidate.json
python3 -B certify.py candidate.json
```

[The search](dual.py) alternates a sparse least-squares step with projections onto unit balls and nonnegative normal jumps. It keeps a feasible rescaling and debits any remaining negative jumps. Numerical candidates can vary across platforms. Only the rational checks give the stated bounds.

## One cube suffices for the construction

Select any collection of pairwise disjoint full lines parallel to coordinate axes through points of $\mathbb Z^3$. Place a site at the midpoint of every unit segment on these lines. Put a site at every remaining uncovered lattice vertex. Call the latter sites A and the midpoints B. Use the power score

$$
|x-s|^2-w_s,\qquad w_A=0.00992105,\quad w_B=0
$$

and assign each point to the lowest score. In a closed unit grid cube, every vertex is either A or paired with exactly one other vertex along a cube edge, giving the site B on that edge. Every local matching extends to a line arrangement by extending its chosen edges in both directions. Two such extended lines could intersect only at a shared cube vertex. The recursion in `cube_matchings` leaves the first available vertex unpaired or matches it to each available neighbor.

Only the sites in the cube can win in its interior. At each point the nearest cube vertex or its matched midpoint has squared distance at most $3/4$. A site outside by at least one coordinate unit cannot compete. An exterior site closer than that must be a midpoint whose reflection in the cube face is present on the same line and strictly closer. On the face the reflected pair ties. Consequently the only positive-area walls lying in a cube face are the patches belonging to midpoints normal to that face. We call these patches seams. Charge them once to each incident cube and count all internal walls twice. In an open box the maximum missing seam charge is $6L^2$.

Coordinates in the checker are doubled when listing a matching. The A15 representative is `000 012 120 201 222`. It has two opposite unpaired corners and three mutually skew matched edges. If all cubes have this type, a cube determines the one across each face by reflection. Indeed the face specifies its A corner, its tangential matched edge and the corner with a normal line. The opposite A corner is forced, and the remaining six vertices form a cycle with a matching fixed by the tangential edge. Propagation gives the usual period-two grid of A15 sites up to symmetry.

### Repairing each volume locally

The checker intersects the rational score half-spaces with the cube by enumerating triples of planes. It takes planar convex hulls, including at nonsimple vertices. Relative to its site $s$, a face with outward area vector $A$ through $y$ contributes $A\cdot(y-s)/3$ to volume. All volumes and vector areas are rational.

Each A site needs volume $1/8$ from each of its eight cubes. Each B site needs $1/4$ from each of four cubes. These targets sum to one within every cube by the matching rule. Across an internal face between sites $s_i,s_j$, oriented from $i$ to $j$, use conductance

$$
g_{ij}=A\cdot(s_j-s_i)/3.
$$

Solve $\sum_j g_{ij}(u_i-u_j)=V_i-\text{target}_i$ with one potential fixed. The checker verifies the full set of equations. Transfer $q=g_{ij}(u_i-u_j)$ from $i$ to $j$, reversing the direction when $q<0$. For face vertex average $c$ and donor site $s$, replace the polygon by a fan with apex

$$
o=c+a(s-c),\qquad a=3q/[A\cdot(c-s)].
$$

The swept pyramid has volume $|q|$. All nonzero fractions $a$ are positive and below $0.047$. Each transferred pyramid stays inside the cone from the donor to this face. The original convex face cones have disjoint interiors. Changes on different faces therefore cannot overlap, and all boundary traces are preserved. The checker re-evaluates the swept volume from the fan triangles. Integer square roots with outward rounding bound the triangle areas.

The resulting A15 cube costs between 5.296950417246 and 5.296950417306. Every other cube costs at least 5.396927622524. This proves the first row of the table.

### What happens when several lines are removed?

Start with A15. Delete any selection of its lines and insert sites at the newly uncovered vertices. Let $k$ count the deleted line segments in a cube. All choices at fixed $k$ are equivalent by symmetry. The four local costs have the form

$$
a_0+a_1k+a_2\binom{k}{2}+a_3\binom{k}{3}.
$$

Successive finite differences give the following enclosures.

| Contribution | Lower | Upper |
| --- | ---: | ---: |
| Original cube | 5.296950417246 | 5.296950417306 |
| Each removed segment | 0.164231454358 | 0.164231454530 |
| Each pair in the cube | 0.046032496870 | 0.046032497258 |
| All three in the cube | 0.072257727846 | 0.072257728578 |

In this explicit construction all interaction terms increase area. Each unit segment belongs to four cubes. In particular an isolated removed line costs more than 0.65692581 per unit length, although a single line has zero density in expanding cubes. The signs here concern the explicit volume repair.

## A bound with arbitrary walls inside the cube

Partition each **original power cell** inside the cube into cones from its site to the positive-height faces. In two matching classes we first split each face into triangles from the vertex average. The checker verifies positive heights, total volume one, cancellation of oriented areas on paired facets, and unit area on each of the six exterior squares.

On each cone $T$ give every local label $i$ a constant vector $q_{T,i}$ from the integer table. Every other label has vector zero. The checker verifies

$$
|q_{T,i}-q_{T,j}|\le1
$$

for all pairs, including zero. For a wall with normal $n$ from $i$ to $j$, its single area dominates the integral of $(q_{T,j}-q_{T,i})\cdot n$. Applying the divergence theorem to each labeled piece gives the sum of outward fluxes on the boundary of the cone as a lower bound on single wall area in its open interior.

For a common facet of cones $T,U$ with area vector $A$ outward from $T$, the two boundary terms for the same label contribute $(q_{T,i}-q_{U,i})\cdot A$. Use the worst value

$$
m_{TU}=\min_i (q_{T,i}-q_{U,i})\cdot A,
$$

including the zero label. For different labels $i,j$ on the two sides, the extra term $(q_{T,i}-q_{T,j})\cdot A$ is at least $-|A|$. The physical wall on that facet contributes $|A|$ in single area and covers the loss. This holds pointwise even if the labels vary across the facet.

For prescribed exterior traces, the lower bound on full area charged to the cube is thus

$$
S+2\sum_{F\text{ exterior}}q_{T(F),i(F)}\cdot A_F
  +2\sum_{TU}m_{TU}.
$$

Here $S$ is the reference seam area and $i(F)$ is the power-cell label on an exterior cone facet. The checker obtains at least 5.290519 in the A15 type and 5.317322 for each other type. No control of internal contacts, triple curves or film lengths enters the estimate.

For partitions of finite perimeter use the same argument with one-sided traces and Gauss–Green on the polyhedral cones. The perimeter of a jump across a common facet counts its area twice in the full sum. On a finite box one can merge all labels outside the finite list of reference labels. This can only decrease perimeter and preserves disagreement with the reference. If the summed perimeter is infinite the lower bound is immediate.

## A boundary-layer estimate without exact trace matching

For $0<r<h<1/2$, inset each unit cube by $r$ on every side. Its new side length is $\lambda=1-2r$. Use a scaled copy of the flux calculation on each inset cube. On its faces compare the actual traces to the reference traces pulled in by the homothety about the cube center. Let $d(r)$ be the summed mismatched face area divided by $L^3$, using actual inset areas. The full flux loss is at most $2d(r)$ by the unit difference bound.

Across each original interior grid face connect the two inset squares by a straight slab. These slabs have disjoint interiors and miss the inset cubes. Wherever the two end labels differ, the slab contains at least one crossing on that normal segment. Slicing the label indicators in that direction shows that the summed perimeter in the slab pays twice the area of these projected disagreements. A missing reference seam must have a mismatch on at least one end. Thus the additional loss is at most $2d(r)$ plus the outer-box allowance. For almost every $r$ this gives

$$
E\ge (1-2r)^2(5.290519+0.026803p)-4d(r)-6/L.
$$

Here $E$ is full relative perimeter per box volume. The slice assertion can also be proved first on polyhedral partitions and the final volume inequality passed to finite-perimeter partitions by [the approximation used in the project](../../proofs/finite.md).

Integrate over $0<r<h$. The inset surfaces sweep the boundary layer with unit normal speed and almost every point is swept once. The competitor's disagreement with the corrected reference contributes at most $D_h$ to $\int_0^h d(r)\,dr$, with $D_h$ defined as in the table for thickness $h$. There are two further terms because the inward copies of the boundary labels need not be the actual reference labels at depth $r$.

**Power cells.** At the cube center all A scores exceed all B scores by $b=1/4-w_A$. Relative scores are affine. A B site that wins on the boundary keeps winning along its inward ray. A winning A can lose to a B only where their score difference on the original face lies between zero and $2rb/\lambda$. An A site cannot win on a nonincident face because its score there is at least $1-w_A>3/4$. For an A and a B at least one tangential score slope on any face has magnitude at least one, since the A is not an endpoint of the B edge. There are at most eight A–B pairs. Each strip therefore costs at most $2rb\lambda$ in scaled area. The total is at most $12r$ per cube, contributing at most $6h^2$ after integration.

For A15 one can do better. On a representative face $x=0$, the A footprint at the origin satisfies $y\le t$ and $y+2z\le 2t$ with $t=(5/4+w_A)/2$. Its area is $3t^2/4$. The other faces follow by symmetry. At depth $r$ in the original face coordinates replace $t$ by $\max(0,t-rb/\lambda)$. The total scaled loss is at most $9tbr\lambda$, giving at most $(9tb/2)h^2$ after integration.

**Volume repair.** Write $s(v)$ for distance to the cube boundary. Split each transferred pyramid into tetrahedra with vertices $o,c$ and two successive face vertices. A point of depth at most $h$ must have barycentric weights $u,v$ of $o,c$ satisfying $us(o)+vs(c)\le h$. Their joint density in a uniform tetrahedron is $6(1-u-v)\le6$. Thus the fraction in the layer is at most $3h^2/[s(o)s(c)]$. Summing $3|q|/[s(o)s(c)]$ over transfers gives less than $10^{-8}$ in A15 and less than $0.7$ in every other type, checked rationally.

Averaging the perimeter bound, using the average of $(1-2r)^2$ at least $1-2h$, now gives

$$
E\ge 5.290519 + 0.026803p -(13.35+24.10p)h -4D_h/h -6/L .
$$

The third row follows at $h=1/12500$. It gives a direct test for proposed improvements. Along any sequence of boxes with limiting area below 5.28833, the lower limit of $D-0.0000004975p$ must exceed $0.00000002242$. This is a necessary condition only. A competitor passing that test still needs an upper area bound and exact volume verification.

## A fully aperiodic example

For an integer $n$, let $b(n)$ be the parity of the number of ones in the binary expansion of $|n|$. At a vertex $(i,j,k)$ abbreviate the three values as $x,y,z$. Take an $x$-parallel line when $(y,z)=(1,0)$, a $y$-parallel line when $(z,x)=(1,0)$ and a $z$-parallel line when $(x,y)=(1,0)$. The tests are mutually exclusive and each ignores the coordinate along its own line.

This partition has no nonzero translation period. In each coordinate direction there is a positive-area seam in a plane perpendicular to that direction. All wall polygons belong to finitely many patterns modulo integer shifts. Hence repeated translates of such a patch force the corresponding component of any period to be rational, since only finitely many perpendicular plane offsets occur modulo one. Some positive multiple would then be an integer period. The traces on grid faces recover the lines. Near an incident corner a grid face has a positive-area seam abutting that corner precisely when a line crosses normally there. For a tangential line the two nearest midpoint sites lie on the face and produce no jump across it, and for an uncovered vertex the A site wins. Repairs preserve these traces. An integer period would thus preserve the lines and, by projection, the coordinate sets where $b(n)=1$. For any positive proposed period $p$, take $n=2^k-p$ with $k$ large. The number of ones of $n$ is $k$ minus the number of ones of $p-1$, whereas the binary expansion of $n+p$ contains only a single set bit. Varying $k$ rules out the period.

On the nonnegative integers $b(2n)=b(n)$ and $b(2n+1)=1-b(n)$. The fraction of equal consecutive pairs in a prefix of length $2N$ is half of one minus the corresponding fraction for $N$, up to an endpoint error. This contraction gives limit $1/3$, also for odd lengths and translated intervals by halving with bounded endpoint errors. Equal bit densities and telescoping transition counts give frequencies $1/6,1/3,1/3,1/6$ for $00,01,10,11$. Reflection preserves the frequencies. Products of the three one-dimensional counts give all 64 cube windows. Exactly $8/27$ of the cubes have the A15 pattern.

The checker encloses the mean full area of the resulting exact unit-volume partition in **[5.508791052310, 5.508791052362]**. Even with freely changed interiors and the same traces, the weighted lower bound is at least **5.428289573604**. The aperiodic pattern lies well above the target.
