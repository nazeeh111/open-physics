# A cubic power diagram with 13 and 16 faces

Work first in a period-one cube. Let $Q=10^{14}$. Divide the following
three seeds by $Q$.

| Orbit | First coordinate | Second coordinate | Third coordinate |
| --- | ---: | ---: | ---: |
| A | 58561539405450 | 58561539405450 | 58561539405450 |
| B | 10061782417847 | 10061782417847 | 10061782417847 |
| C | 16526198979858 | 42236463696790 | 24035927217172 |

Close the set modulo integer translations under cyclic coordinate permutation,
inversion and $(x,y,z)\mapsto(x+1/2,1/2-y,-z)$.
The orbit sizes are 8, 8 and 24. Give the sites in each orbit a common
power weight, with $h_C=0$. The two unknown weights lie in the rectangle
$$
 Qh_A\in 262655923513+[-200,200],\qquad
 Qh_B\in -490241276364+[-200,200].
$$

**Claim.** Some choice of weights in this rectangle makes every volume
$1/40$. Scaling all lengths by $40^{1/3}$ gives a partition with
32 thirteen-faced cells and eight sixteen-faced cells per period.
The mean full area lies strictly between 5.322027940357 and 5.322027941660.

**Verification.** [forty.py](forty.py) tests each orbit representative.
In coordinates relative to a site, a neighbor at displacement $d$
gives the inequality $2d\cdot y\le |d|^2+h_i-h_j$.
First list triple intersections at the midpoint weights, retaining
the feasible ones. Every retained vertex is simple and every pair of
active planes on a retained vertex occurs at exactly two such vertices.

Each vertex is affine in the weights. The checker verifies strict slack
on all its other planes and norm below $1/4$ at the four corners, so
these bounds hold throughout the rectangle. Neighbors farther than
$3/5$ need no enumeration. Their slack exceeds
$(3/5)^2-(3/5)/2-2/100>0$. The origin is interior and translates
of each site bound its cell. As in the [tilt check](argument.md), all
edges from the listed vertices end at listed vertices. Connectivity
of the polytope graph proves exhaustiveness.

Summing signed tetrahedron volumes at the corners gives the following
signs for each of the two representative volumes A and B. The volume at
the corner with both weights low is below $1/40$. At the corner with both weights high it is above.
Increasing a cell's own orbit weight enlarges its region strictly, since
a face with orbit C moves outwards. Increasing the other unknown weight
can only shrink it. Thus for each fixed $h_B$ there is a unique
$h_A$ making A's volume correct. This root varies continuously by
compactness and uniqueness. On this graph B's volume brackets $1/40$
at the endpoints, so the intermediate value theorem supplies both equalities.
Orbit C then has the correct volume by subtraction.

For each vertex the checker encloses each coordinate by rounding the
corner values outwards to a grid of step $10^{-18}$.
It projects half the sum of successive vertex cross products onto each
outward unit normal, bounding square roots by integer comparisons.
The final mean includes the factor $40^{2/3}$ from scaling.
The [integer transcript](forty.txt) gives both endpoints over a common denominator.

The curved-film experiment starts from the closely related floating-point
sites in [films.jsonl](films.jsonl). Its area has no role in this
flat construction proof.
