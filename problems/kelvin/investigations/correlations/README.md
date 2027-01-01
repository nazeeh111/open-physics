# What can two-point data tell us about Kelvin's problem?

[Read the 18-page paper](chords.pdf) · [LaTeX sources](../../paper/arxiv/chords.zip) · [Replay the tests](../../REPRODUCE.md)

Choose a point uniformly and ask whether moving it by a displacement
changes its cell. The answer is a single probability for each displacement.
The following three drafts distinguish two ways to impose consistency on
these probabilities.

* [A finite test for the ball](obstruction.md) uses 3,079 points in a
  plane. The ball overlap formula passes every homogeneous linear cut inequality.
  The finite test still rules it out as the pair data of a random
  partition. For cells of diameter at most \(2R\), the same argument
  forces a quadratic correction of magnitude at least \(3/(224R^2)\)
  whenever the isotropic disagreement has a second-order expansion.
* [A quantitative finite graph formula](multicut.md) gives a nonnegative
  weighted pair objective. Its minimum over true capped partitions
  brackets \(K_3\) in an interval of width \(48\eta\) on a graph with
  \(O(\eta^{-30})\) vertices. The graph can be enormous and enumerating
  all partitions remains expensive.
* [The loss from fractional covers](relaxation.md) evaluates the limit
  of the same objective when every allowed block has a weight and the
  weights at each site sum to one. Even with the exact cardinality cap
  on every block, this relaxation converges to the surface area of the
  unit-volume ball. Its limiting ratio to the true optimum is therefore
  \((36\pi)^{1/3}/K_3\).

A key step used in the first two proofs is the six-chord argument. From
three differently labeled points, reflect each point through the midpoint
of the other two. The six collinear triples involving the original points,
the reflections and the centroid cannot all satisfy the rule that a middle
label must agree with one end. Counting these failures bounds a
three-label event by pair probabilities.

These results concern the unrestricted Kelvin value defined in
[the window theorem](../../proofs/finite.md). They neither improve its
current numerical lower bound nor identify a minimizer. The finite
obstruction itself requires no perimeter theorem.

## Reproduction

From the project directory containing this file, run

~~~sh
python3 -B verify.py
~~~

The script uses only the Python standard library and reads the doubled
A15 sites from [the project's exact checker](../../proofs/exact.py).
It checks all 877 partitions of the seven points of the local argument.
Among them 372 make the original triangle tricolored. For each one of the
six tests there is a partition in which it gives surplus one and all five
others give zero. Thus in any nonnegative linear combination of these
six surpluses bounding the tricolor indicator pointwise, each coefficient
must be at least one.

The script reconstructs both finite planar tests, with exact lattice
coordinates and rational bounds. It checks kernel moments and inequalities
using integer powers and fractions, and tests the clock probabilities
on 2,025 pairs of simplex points, including zero coordinates. The signed
kernel is used only in the proof. Its positive mixture is also tested
on two actual grid assignments with 4,096 voxels each.

| Assignment | Voxel perimeter density | Enclosure for the mixed graph objective |
| --- | ---: | ---: |
| Eight unit cubes | 6 | [5.978954, 5.991334] |
| A15 voxel assignment | 1835/256 | [7.142292, 7.154673] |

Here \(L=2,\ h=1/8,\ a/h=2^{-40}\). The second input uses rational
power parameter \(1.26\), assigns each voxel by the score at its center,
and repairs 64 assignments to give each of the eight labels 512 sites.
This coarse staircase has substantially more area than the smooth or
polyhedral A15 model.

For the graph calculation the 26 oriented nearest grid displacements
give the exact spherical disagreement \(d(r)\) through \(r=h\) by
trilinear interpolation. If \(x,y,z\) denote the mean disagreement
fractions at face, edge and corner neighbors, respectively, the formula
with \(b=r/h\le1\) is
\[
 d(r)=\tfrac32 xb + (2y-4x)b^2/\pi+(3x-3y+z)b^3/(4\pi).
\]
It follows from the spherical means of \(|e_1|,|e_1 e_2|,|e_1e_2e_3|\),
which are \(1/2,2/(3\pi),1/(4\pi)\). The script integrates these powers
against the mixed kernel analytically. In the notation of the graph
formula, for \(h\ge4a\), \(j=1,2,3\), and \(m_j=\int t^j k(t)\,dt\),
\[
 \int_0^h (r/h)^j J_a(r)\,dr=
 \frac{3}{h(8j-9)}
 \left[(a/h)^{1/8} F(4)-(a/h)^{j-1}m_j\right].
\]
The contribution above \(h\) lies between zero and the tail mass
\((a/h)^{1/8}F(4)/(3h)\). Fractional powers and \(\pi\) are enclosed
by rational intervals. The enclosures are for the displayed assignments.
No minimum on a large graph has been computed.

## Related work

The [exponential clock scheme of Buchbinder, Naor and Schwartz](https://cris.tau.ac.il/en/publications/simplex-partitioning-via-exponential-clocks-and-the-multiway-cut--2/)
provides the shared random rounding. The graph argument derives the
probability estimate it needs directly. Broader context includes
[Esedoğlu and Otto on multiphase nonlocal interface energies](https://websites.umich.edu/esedoglu/Papers_Preprints/esedoglu_otto.pdf)
and [García Trillos and Slepčev on graph total variation](https://www.math.cmu.edu/users/slepcev/cont_TV_PC_new.pdf).
Their convergence results are background. The approximation here uses
the specific chord weights and the project's finite window comparison.
