# A crossing of triangular strips

## The sites

Start with an $m$ by $n$ rectangle of unit squares. Put $h=\sqrt3/2$.
Repeat the rectangle by the vectors
$$
 U=(m+h,1/2),\qquad V=(-1/2,n+h).
$$
The east gap between neighboring rectangles admits a chain of $2n$
equilateral triangles. Each vertical unit segment along one side is
the base of a triangle with apex at the height of its midpoint on the
other side. Use the same rule on the north gap, giving $2m$ triangles.
The four remaining corners at the crossing form a unit square spanned
by $(h,1/2)$ and $(-1/2,h)$, rotated by 30 degrees. These tiles partition
the repeat. Their total area is $mn+1+h(m+n)=\det(U,V)$.

Write $S=mn+1$ and $T=2(m+n)$ for the square and triangle counts.
Take vertical period one. The sites associated to the planar tiles are

* two sites at every vertex at heights $1/4$ and $3/4$,
* one site at the midpoint of every edge, at height $1/2$ for directions
  that are multiples of 60 degrees and at height zero for the other directions,
* one site in each square halfway from its center to each edge midpoint,
  at the height opposite that midpoint,
* one site at each triangle center, at the height opposite its three edge
  midpoints, which all have the same height.

Opposite heights differ by $1/2$ modulo one. On the two-dimensional
torus there are $2S+3T/2$ edges and $S+T/2$ vertices. The number of
three-dimensional sites is therefore
$$
 N=8S+7T/2=8(mn+1)+7(m+n).
$$
A common dilation makes the period volume $N$. Solve for periodic power
weights giving volume one per cell before relaxing the walls and lattice.
The solver can change traces on every grid face. No cube boundary data
from the [line construction](../defects/README.md) are imposed.

## How many triangles must touch another triangle?

This count applies to every edge-to-edge periodic tiling by unit squares
and equilateral triangles. At a vertex the numbers of squares and triangles
must be one of $(4,0),(2,3),(0,6)$ by angle sum. Write $B$ for the number
of vertices with six triangles. At a mixed vertex the two squares are
either consecutive or separated. Let $C,D$ count these two cases respectively.

Write $e$ for the number of edges flanked by two triangles. Counting the
triangle corners and then both ends of the shared edges gives
$$
 T=2B+C+D,\qquad 2e=6B+2C+D=T+4B+C.
$$
Thus $e\ge T/2$. At equality there are no six-triangle or consecutive
mixed vertices. A four-square vertex cannot adjoin a separated mixed
vertex, because the edge at the four-square end has squares on both
sides. Hence on a connected tiling with triangles, equality requires
every vertex to be of the separated mixed type. The $1$ by $1$ crossing
attains equality. In the general crossing the two chains have
$(2m-1)+(2n-1)=T-2$ contacts, two fewer than in parallel periodic strips
with isolated triangle rows.

For a planar edge let $k$ count adjacent triangles. Then
$\sum k=3T$ and $\sum k^2=3T+2e$. In the matched 30-cell comparison the
verified incidence histogram of the number of 15-faced neighbors of a
12-faced cell equals that of $2k$ on the planar edges. The number of
15-to-15 hexagons equals $e$. These correspondences are checked on the
specific constructions. An arbitrary deformation of a tiling need not
preserve its incidence.

| Pattern per 30 cells | No 15-faced neighbors | Two | Four | Variance |
| --- | ---: | ---: | ---: | ---: |
| Parallel | 2 | 4 | 4 | 2.24 |
| Crossing | 0 | 8 | 2 | 0.64 |

Both patterns average 2.4 such neighbors over their ten 12-faced cells.
The combinatorial bound on $e$ concerns contacts only. It provides no
general inequality between contact counts and wall area.

## Matched counts in larger periods

Write $A$ for the A15 mean full area in the same numerical chart.
Let $L_j$ be the total excess over A15 of one period of the parallel
strip with $j$ squares followed by one pair of triangles. For the
crossing with mean area $F_{mn}$, the quantity compared is
$$
 \Delta_{mn}=N(F_{mn}-A)-mL_n-nL_m.
$$
Equivalently add $mn-1$ A15 periods to the crossing, and compare
against $m$ copies of one parallel strip and $n$ copies of the other.
The two sides have the same numbers of cells of each type. This is
an accounting comparison of separate repeating structures. No joining
cost is assumed for an interface between different materials.

A diagnostic predictor assigns an excess $\alpha T+\beta e$.
Use only the triangular tiling and the archived strip with 15 squares,
whose periods both have $T=2$ and have $e=3,2$ respectively.
Their total excesses give $\beta=L_0-L_{15}$ and
$\alpha=(L_{15}-2\beta)/2$. The [numerical comparison](comparison.txt)
shows the prediction errors on all six crossings. No crossing enters
the two coefficients.
