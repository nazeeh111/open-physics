# Scope and mass parameters of the pole arguments

This is a proposed mathematical proof for algebraically independent mass ratios. The independent checks cover individual arguments and exact computations. The full algebraic proof has not been formalized in Lean.

## Which hypotheses suffice

Normalize $G=1$ and $\sum m_i$ or one selected mass by changes of time unit. Taking $m_4=1$, assume temporarily that $m_1,m_2,m_3$ are algebraically independent over $\mathbb Q$. Equivalently, for the original masses the ratios $m_i/m_4$ for $i\le 3$ are algebraically independent over $\mathbb Q$. This hypothesis is invariant under every relabeling. Indeed changing the reference mass gives an invertible rational coordinate change on the positive mass chart. It implies algebraic independence over the algebraic numbers, and implies the analogous two-ratio condition inside every triple. Every use of an algebraic specialization assumes only this mass hypothesis and, for a full infinity conic, an independent generic parameter on that conic. It imposes no independence of the physical positions, inertia, potential or angular momentum.

The argument below is the first proof route. The [new surface argument](surface-incidence.md) and [null-conic proof](star-line.md) remove mass restrictions in the dimension-two step. For clarity, here is the original order of application.

1. [The dimension argument](adjacent-boundary.md) with [the four-body refinement](two-zeros.md) restricts the dimension of the complex closure of all six signed lengths to zero, one or two under arbitrary positive masses. Dimension zero gives constant lengths. The separate mechanical rigidity argument then supplies a relative equilibrium.
2. **Curves.** At a pole of a nonconstant projective distance curve at least two maximal lengths are necessary by the inertia equation, and six are impossible by the potential. Five are excluded by [curve-single.md](curve-single.md). For two disjoint maximal edges, unequal pair products give full rank by the orthogonal midpoint calculation in [curve-rank.md](curve-rank.md). Its conclusion would require two masses equal. For two adjacent maximal edges [adjacent-maximal.md](adjacent-maximal.md) gives a direct mass tie. Three maximal edges are a path, star or triangle. The path is impossible for all positive masses by [path-exclusion.md](path-exclusion.md). The star is excluded under the triple-ratio hypothesis by [star-reduction.md](star-reduction.md). A triangle gives full rank since the three vectors from the remaining vertex are null with nonzero pairings. The triangle conclusion of [curve-rank.md](curve-rank.md) then violates the mass hypothesis. Finally four maximal edges have to be a cycle by [curve-two.md](curve-two.md), and [cycles.md](cycles.md) excludes the possibility that all poles are cycles.
3. **Surfaces.** Every infinity component of a projective irreducible surface is a curve. The potential and inertia require one, two or three generic homogeneous zeros. Four zeros would leave only a finite projective set. Eliminate two zeros using [surface-disjoint.md](surface-disjoint.md) and [surface-mixed-adjacent.md](surface-mixed-adjacent.md), with the clarification below. Eliminate three zeros forming a star by [surface-star.md](surface-star.md), then a single zero by [surface-single.md](surface-single.md) using connectedness and the preceding exclusions. The single-zero argument does not require a path exclusion. Eliminate the three-zero path by [surface-path.md](surface-path.md). Only the triangle of zeros remains. The independent [two-scale triangle proof](surface-triangle.md) excludes weaker poles on this component under arbitrary masses. Different triangles of zeros cannot meet, so connectedness forces the same triangle everywhere. Its physical lengths have no divisorial poles and must be constant on the finite projective normalization. An immediate contradiction is also available here. At infinity the three other lengths have poles, so the fixed three-term potential would equal the full potential. On the positive real orbit the omitted three terms are positive.

### Clarification for the nonvanishing adjacent two-zero cases

The same proportionality argument now treats the two-unit and weak-pole alternatives in [the adjacent calculation](surface-mixed-adjacent.md). It is useful to state the reason separately. If all normalized squares remain proportional, the scaled derivation acts by zero on the residue field because at least one ratio is a transcendence basis of the projective curve. Write $\sigma=(h\delta z/z)_0$ and $h=z^\gamma$, $\gamma>0$. An ordinary squared distance of maximal pole order has order $-2$. Its third derivative after the frozen time rescaling has leading multiplier
$$
              (-2)(-2-\gamma)(-2-2\gamma)\sigma^3 .
$$
This follows by three applications of the product rule on a power of $z$ times a unit. Its normalized leading square along affine motion is quadratic or lower, so $\sigma=0$. Then the first and second derivatives of all normalized squares vanish. Thus the affine lines have constant Gram matrix. The velocity vectors are totally isotropic and any common nonzero null direction would be orthogonal to the limiting nondegenerate plane. This is impossible. All normalized velocities consequently vanish, contradicting the minimal time scale as proved using the frame in the same note.

## From algebraic independence to a single algebraic exceptional locus

There is a separate logical gain here. Even if some of the local arguments impose infinitely many nonresonance conditions indexed by rational orders, the true nonrigid mass locus is semialgebraic over the rationals. Therefore once the three dimension cases above have been established it lies inside a single proper homogeneous algebraic hypersurface defined over the rationals. This conclusion gives no explicit polynomial or degree bound.

For a proof, introduce centered real positions $q_i$, velocities $v_i$ and inverse lengths $s_{ij}>0$. Impose
$$
       \sum m_i q_i=\sum m_i v_i=0,\qquad
       s_{ij}^2(q_i-q_j)^2=1 .
$$
Use the polynomial derivation
$$
 \delta q_i=v_i,\quad
 \delta v_i=\sum_{j\ne i}m_j s_{ij}^3(q_j-q_i),\qquad
 \delta s_{ij}=-s_{ij}^3(q_i-q_j)\cdot(v_i-v_j),\quad
 \delta m_i=0 .
$$
The inverse-length equations are preserved, either by differentiation or by uniqueness from the physical local solution. Let $I=\sum m_i q_i^2$. In the polynomial ring over $\mathbb Q$ with all these entries as indeterminates, form the increasing sequence of ideals generated by $\delta I,\ldots,\delta^k I$. The Hilbert basis theorem gives a finite $k$ at which $\delta^{k+1}I$ belongs to the preceding ideal. The product rule then makes that ideal stable under $\delta$, so it contains all further derivatives. Thus the simultaneous vanishing through this order forces constant inertia by analyticity of the local collision-free solution. Conversely every true constant-inertia orbit satisfies the equations.

Add to these finitely many equations the strict inequalities on the masses and inverse lengths, and
$$
               \sum_{i<j}((q_i-q_j)\cdot(v_i-v_j))^2>0.
$$
A nonconstant length on an interval has nonzero derivative somewhere. Shifting to such a time proves that the projection to the normalized mass space is exactly the set supporting an orbit with constant inertia and changing distances. The fixed-distance rigidity theorem identifies this with the exceptional locus in the original conjecture. No particular finite derivative order was assumed sufficient.

Real quantifier elimination gives a Boolean combination of finitely many signs of rational polynomials in the independent mass chart. Remove identically zero polynomials. Wherever their product is nonzero the signs are locally constant. Any exceptional point there would thus yield an open exceptional neighborhood, which contains a triple algebraically independent over $\mathbb Q$ by countability of polynomials and the Baire theorem. This contradicts exclusion at all such triples. Therefore the exceptional set is contained in the zero set of the product. Clearing the denominator after replacing the chart coordinates by $m_i/m_4$ proves the homogeneous assertion.

This argument applies to every fixed number of bodies for which an analogous generic exclusion is available. Separately, for every fixed number of bodies, existence of any positive real counterexample would imply one with **real algebraic** masses, initial positions, velocities and inverse lengths. The same finite existential formula is true in the real numbers if and only if it is true in the real closed field of real algebraic numbers, by real-closed-field quantifier elimination. This does not imply rational inputs suffice. It does give a terminating decision procedure in principle by Gröbner ideal membership followed by real quantifier elimination, without a claim that this procedure is computationally practical.

No continuity argument removes the exceptional mass set. Existence of states satisfying finitely many polynomial equalities and strict inequalities need not survive a parameter perturbation. Even a compact family of possible states can have its parameter projection supported only on a hypersurface. Thus a generic theorem, including the homogeneous formulation above, leaves a genuine all-masses problem.

## Replay

Use Python with SymPy for the small symbolic checks. The large path and star tests use only the Python standard library. Run the following commands from this directory with SymPy installed.

~~~sh
python3 -B check_cycles.py
python3 -B check_star.py
python3 -B check_surface_single.py
python3 -B check_surface_star.py
python3 -B check_surface_path.py
python3 -B path_exact.py 0
python3 -B path_exact.py 1
python3 -B path_n.py
~~~

The two exact velocity calculations give the three inactive ranks 24 of 24, vanishing rank 56 of 56, unit rank 1216 of 1216 and active-middle rank 35 of 35. The path elimination gives mixed resultant 6189 modulo 8191. At the unit specialization the two degrees are 263 and 310 and the gcd degree is 88, all accounted for by the universal factors of exponents 4, 4, 12, 22. These numbers do not measure a number of trajectories tested.
