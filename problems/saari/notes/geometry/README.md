# A proposed proof of spatial four-body rigidity

**Claim for review.** Let $G>0$ and $m_1,\ldots,m_4>0$. Let four Newtonian point masses in $\mathbb R^3$ move without collision on a time interval with nonempty interior. If their scalar moment of inertia about the center of mass is constant, there is a constant vector $\Omega$ such that
$$
              \dot q_i(t)=\Omega\times q_i(t)
$$
in the barycentric inertial frame. The positions $q_i$ are measured from the moving center of mass. This covers unequal masses, isolated or persistent rank loss, and arbitrary angular momentum.

This is a research manuscript with long algebraic arguments and exact computer calculations. It is offered for independent scrutiny. The [Lean project](../../lean/README.md) verifies mechanical implications used at the beginning and end, together with several independent results. **The intervening algebraic proof has not been formalized.** No assertion about five or more bodies follows from the four-body case alone.

The sections below assemble the proof and identify which parts of earlier, more restricted arguments it uses. Each linked note is part of the manuscript. The [replay guide](../../VERIFY.md) distinguishes exact arithmetic from diagnostic examples. The [explanatory paper](../../paper/inertia.pdf) gives a shorter tour.

## 1. From a real orbit to an algebraic question

Measure time so that $G=1$. Write $w_{ij}=m_i m_j$, $M=\sum m_i$, $r_{ij}=|q_i-q_j|$. Use $K$ for twice the kinetic energy and the sign convention that the gravitational potential energy is $-U$. The identities
$$
       I=\sum m_i |q_i|^2=M^{-1}\sum_{i<j}w_{ij}r_{ij}^2,\qquad
       I''/2=K-U,\qquad U=\sum_{i<j} w_{ij}/r_{ij}
$$
and energy conservation give $K=U$ constant and positive. Positions and velocities remain bounded, with each $r_{ij}\ge w_{ij}/U>0$. Analyticity and the ODE extension criterion give a complete real orbit with compact phase closure. See [recurrence and angular momentum](../continuation/recurrence.md).

Take the complex Zariski closure of the six **lengths** on the real arc, retaining their signs under algebraic continuation. In plain terms, keep all polynomial identities with complex coefficients that hold on the arc. Their common zero set is irreducible because analytic germs form an integral domain. Its dimension $d$ is the number of algebraically independent distance functions. Squaring does not change $d$. In the complex calculation a vector square means the bilinear dot product, without conjugation. A nonzero vector can have square zero. Neither the continued signs nor the complex limits are assumed physical.

We may also retain the phase data, including all products needed for differentiation. Newton's law gives a rational derivation away from zero lengths, preserving the ideal of identities on the real orbit. Thus every successive time identity holds in the phase function field. A point on the boundary of the algebraic closure need not be reached in complex physical time.

Here are three technical conventions used throughout.

* **Finite extension of the distance field.** When positions are expressed in a frame determined from the Gram matrix and finitely many square roots, the velocities in that same frame are algebraic over the signed lengths. See [the velocity proof](../two-modes.md), [the full-rank construction](two-zeros.md) and [the rank-two construction](curve-two.md). Briefly, at a real configuration the highest velocity terms of the successive potential derivatives are the coefficients of the potential on a free straight-line motion. If all vanish, continuing this free motion to infinity shows every squared distance is constant. Every omitted reciprocal at infinity had a strictly positive initial value. Even for complex trial velocities, the quadratic coefficients force the velocity differences into a common null line, and their linear coefficients then force that line perpendicular to the position span. The graph of different velocity values is connected if any velocities differ, so its position differences span all position differences. At real rank at least two this is impossible. Compactness of projective velocity space gives a finite subcollection of equations with no common leading direction. The property persists on a Zariski open set by properness. The rank-one case is handled directly by [the collinear argument](../two-modes.md).
* **At infinity.** Homogenize with a common coordinate $t$ in $[r_{12}:\cdots:r_{34}:t]$. Physical lengths on the affine chart are the homogeneous lengths divided by $t$. At a generic point of a boundary divisor, normalize by any length having the largest pole order and call its reciprocal $z$. A nonzero homogeneous edge is maximal. A zero may indicate a bounded length or a smaller pole. In the notes on surfaces graphs usually list the **zeros**. In the notes on curves the graphs usually list the **maximal edges**. Complementation exchanges a star and a triangle.
* **Clocks.** Work on a finite normalization with a valuation above the boundary. Derivatives may decrease orders. The [time-scale construction](two-zeros.md) uses the order of the derivative of $z$, the derivatives of independent residue coordinates, and the skew rate of a moving frame. Multiplying by a suitable power of $z$ gives an order-preserving operator. For curves the residue constants are complex numbers. For surfaces and threefolds the residue field can move. When rescaling time by its value at the initial point of a formal Taylor expansion the factor is held fixed. This differs from differentiating a power of $z$ along the field. These distinctions affect the indicial equations.

## 2. Eliminating dimensions four and three

The possible tetrahedra have six squared distances. The two scalar level equations give $d\le4$. The first part below actually works for arbitrary body count.

1. [Finite adjacent collision](adjacent-boundary.md). For $N\ge4$ the maximal dimension $3N-8$ after imposing the two levels is impossible. The proof first obstructs the approach to a general configuration with just two adjacent zero lengths by comparing the two exact third derivatives after a time rescaling. A separate irreducibility and incidence argument forces such an approach at maximal dimension. This proves $d\le3N-9$, so $d\le3$ here.
2. [One zero at infinity](infinity.md). If $d=3$, any irreducible component of the hyperplane at infinity has dimension two. The potential requires at least one homogeneous zero and inertia permits at most two at a generic point. The one-zero case is impossible. With two zeros the component must be the full quadric on the other four lengths.
3. [Two zeros at infinity](two-zeros.md). The adjacent case is impossible. The two physical lengths of any surviving disjoint pair are bounded on the corresponding divisors. Connectedness and the incidence argument in that note force the same pair everywhere. The two lengths have no poles on the finite projective normalization. Both are constant, leaving at most two independent distances. This contradicts $d=3$.

The dimension argument uses the standard facts that a positive-dimensional projective variety meets every hyperplane, that such a section of an irreducible projective variety of dimension at least two is connected, and that a rational function on a normal variety regular at every codimension-one point is regular. In particular a function with no divisorial poles on the complete normalization is constant. We use connectedness on the projective image, before taking finite covers that might separate branches.

## 3. Eliminating a surface of distances

If $d=2$, an irreducible component at infinity is a curve. Its generic zero graph has one, two or three edges. Four zeros would leave at most two nonzero coordinates subject to the inertia equation and thus finitely many projective points. Here is the mass-independent route through all cases.

| Homogeneous zeros at a generic point | Argument used |
|---|---|
| Two adjacent | [Mixed adjacent calculation](surface-mixed-adjacent.md), including the weak-pole correction. The [finite obstruction](all-adjacent.md) also excludes an isolated affine point with just those two zeros. |
| Two disjoint | Use [the common reduction](surface-disjoint.md) with [fast time](disjoint-fast.md) and [natural time](disjoint-natural.md). These replace the generic-mass exclusions. |
| Three along a path | [Path reduction](surface-path.md) through the leading equations, then [active middle force](path-active.md) and [inactive middle force](path-local.md). |
| Three forming a triangle | [Two-scale triangle proof](surface-triangle.md). The internal lengths have no smaller poles. This result is used globally. |
| One | Use [the one-zero calculation](surface-single.md) for the rank and frame, the single varying column at natural time, the grouping of squares at fast time and the cubic determinant test. The [incidence proof](surface-incidence.md) gives the mass-independent replacements for the other steps. |
| Three sharing a vertex | [Four points on the null conic](star-line.md), using only the leading reduction of [the star calculation](surface-star.md). |

More explicitly, [surface-incidence.md](surface-incidence.md) proves that a surface must have a three-spoke zero component. At a proposed meeting point of two adjacent zeros, local divisibility of $t$ by their product on the normalization contradicts the nonzero potential. The remaining single-zero components, after squaring, are constrained to specific lines. Unless the section consists only of triangles of zeros, connectedness leaves a complementary pair, say $12,34$. The product
$$
                  (U r_{12}/w_{12}-1)(U r_{34}/w_{34}-1)
$$
in the physical lengths would be identically one. On the real arc it exceeds one. In the triangle-only alternative the same three bounded lengths would be constant globally and would exhaust the potential at a pole, also impossible by positivity. Finally [star-line.md](star-line.md) rules out the required three-spoke component. The fourth null vector in its kinetic identity is the negative weighted sum of the three spoke vectors. The negative coefficient introduced there is a constraint from eliminating translation. All four physical masses are positive.

## 4. Eliminating a curve of distances

If $d=1$ the normalization of the finite phase extension is a complete algebraic curve. A nonconstant length has a pole. At each such place at least two lengths are maximal by inertia and at most five by the nonzero potential. The following table now lists the **maximal** edges. The projective rank at the boundary is independent of the real rank at a typical instant.

| Maximal edges | Exclusion |
|---|---|
| Five | [One exceptional length](curve-single.md). |
| Two disjoint | [Full rank](curve-rank.md) and [the matching calculation](matching.md), then [the rank-two rectangle](rectangle.md). Rank one is impossible since the nonzero edge vectors are orthogonal and both have nonzero square. |
| Two adjacent | [First reduction](adjacent-maximal.md), [mass tie](tied-adjacent.md) and [exceptional balance](adjacent-resonance.md). |
| Three along a path | [Leading ratio](curve-path.md) and [incompatible coefficients](path-exclusion.md). |
| Three forming a triangle | The three vectors from the other vertex are null with nonzero pairings and have invertible Gram. Use [the full-rank restriction](curve-rank.md) and [three exceptional spokes](full-star.md). |
| Three sharing a vertex | The maximal-star proof below. |
| Four | [Two exceptional lengths](curve-two.md) forces a cycle. This last case is excluded globally by [the signed-length count](cycle-contact.md), including [the frequency tie](cycle-tie.md). |

### The maximal star with arbitrary masses

For maximal edges $14,24,34$ use [the star reduction](star-reduction.md) for its scaled equations, its exclusion of two faster zeros, its weak-pole argument and its unit-case projection. Its earlier generic-mass tests are replaced in this proof.

1. If an inner length vanishes then at least two vanish at the largest order by the positive constant potential. The case of precisely two at that order is excluded directly. For three at that order see [the zero scaled clock](star-slow.md) and [the nonzero scaled clock](star-fast.md), with [the sign calculation](star-norm.md).
2. Among the remaining inner lengths a smaller pole is impossible by the weak-pole argument. With three inner units, the star reduction excludes a defective force and shows that either the force is scalar or the force or Gram matrix is singular.
3. Use [the scalar case](star-scalar.md), [the nonscalar collinear case](star-collinear.md) and [the rank-one case](star-rank-one.md) with [mass separation](rank-separation.md). These cover all choices including a rank-one Gram and rank-one force together. The scalar branch uses the [equal inner argument](equal-star.md) when the inner masses coincide. The repeated-length and distinct-length calculations in the last branch retain the sign choices of all exterior reciprocals.

### Why cycles require a global argument

At this point every pole would have four maximal edges. The two remaining lengths form a partition into two binaries and are both units by [the cycle equations](cycles.md). If all poles have the same partition those two lengths are constant. Their terms would give the whole potential at a pole, impossible on the positive real arc. For different partitions the [contact argument](cycle-contact.md) constructs a linear function of the two signed binary lengths. It vanishes to at least three times the maximal pole order at places with that frequency choice. At other partitions it has at most the maximal pole order. The total numbers of zeros and poles of a nonconstant meromorphic function on a complete curve agree, with multiplicities. Three partitions cannot meet the resulting bounds. The only ambiguities reduce to masses $a,a,b,b$, resolved there with [the two-pair test](cycle-tie.md). This uses the indicated portions of [the equal-mass cycle proof](equal-cycles.md), including its formal expansion rules, without assuming equality of all four masses in the general count.

## 5. Rigidity and scope

There is no possible pole, so $d=1$ is excluded. At $d=0$ every signed distance on the physical interval is constant. The [fixed-distance proof](../continuation/entire.md) gives a single constant rotation in three dimensions. This last step also has an independent [Lean statement](../../lean/Acceptance.lean).

The proof uses the dimension reductions and the local and global exclusions together. [The earlier generic route](scope.md), [equal-mass specialization](equal.md), [alternative pair-sum argument](pair-sums.md) and intermediate generic elimination scripts are retained to permit comparison. None of the genericity assumptions in those alternatives is used as a density argument for the theorem above. Compactness of real orbits alone would not justify such an argument.

The obstacle to an immediate generalization is precise. With $N>4$, an inner cluster may have more than two independent centered labels and more than one zero-frequency mode. A cycle can also coexist with several unrelated partitions at infinity. The incidence and pole counts above do not exhaust that larger set of graphs.
