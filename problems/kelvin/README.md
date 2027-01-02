# Kelvin Atlas

**Can a wave through thousands of cells reduce the surface area of the Weaire–Phelan foam?**

[![Kelvin Atlas. Six turquoise fourteen-faced cells and two gold twelve-faced cells, separated to expose their shared walls.](visual/kelvin-atlas.png)](https://nazeeh111.github.io/open-physics/)

**[Open Kelvin Atlas](https://nazeeh111.github.io/open-physics/)** · [Offline atlas](https://github.com/nazeeh111/open-physics/raw/refs/heads/main/problems/kelvin/output/Kelvin-Atlas.zip) · [Research paper](output/pdf/Collective-stability.pdf) · [Proof companion](output/pdf/Proof-companion.pdf) · [LaTeX sources](paper/README.md) · [Download the research files](https://github.com/nazeeh111/open-physics/raw/refs/heads/main/problems/kelvin/output/Kelvin-research.zip)

Kelvin asked how to divide space into equal volumes with the least wall area. The [Weaire–Phelan construction](https://doi.org/10.1080/09500839408241577) repeats a cube containing eight cells. A deformation repeating in that cube can miss a wave that returns to its starting point only after a thousand cubes.

**Under the stated smooth geometry assumptions, no infinitesimal wave lowers the area at any wavelength.** The [calculation](proofs/directions.md) covers the continuum of frequencies, including waves that never repeat. Its hypotheses include the existence and regularity of a stationary reference foam. The [edge calculation](investigations/robin/robin.pdf) and [reconstruction of 2,400 triangles](investigations/rebuild/README.md) check separate parts of those inputs. The [boundary calculation](investigations/interior/boundary.md) removes the interior curvature ceiling from this comparison and [terminal estimates](investigations/interior/terminal.pdf) cover the ends of the edges. A [construction of the reference charts](investigations/interior/construction.md) now checks 3,109 regular panels and the joining data. We have not reconstructed the complete existence proof.

**What if different regions rotate or choose different neighbors?** A [test in balls of radius six](investigations/patchfields/README.md) lets each observation choose its own placement and cell names. To beat 5.28833, the partition must differ from the explicit graded foam by more than the stated tolerance. Two independent calculations checked the fields on 1,430,784 triangles. For a smooth stationary reference, a [separate conditional argument](investigations/orientation/linear.pdf) shows that the area saved cannot grow faster than the volume of the regions that fail a fixed local test.

**The full area per unit-volume cell exceeds 5.180253**, including for nonperiodic foams with unbounded or disconnected chambers. A [50 by 50 table](investigations/transportclock/README.md) specifies how to sample nearby cells as time passes. A [radial change of measure](investigations/transportclock/radialmap.pdf) prices that choice of samples. An [independent calculation](investigations/layercheck/README.md) integrates the same table using different formulas.

In high dimensions the least full perimeter divided by that of a unit-volume ball [tends to √2](investigations/gaussian/gaussian.pdf). This includes [Novaga and Song’s periodic question in version 1](https://arxiv.org/pdf/2611.34898v1#page=20). Their [second version](https://arxiv.org/pdf/2611.34898v2#page=20) discusses related work in progress. Two further results [compute the typical area of a random lattice cell](investigations/rays/rays.pdf) and [lower it by moving its triple junctions](investigations/rays/moving.pdf). These give an asymptotic upper bound. The optimal first correction is unknown.

**Kelvin’s problem in three dimensions remains open.** Our best explicit construction has the same incidence as Weaire–Phelan. Two different exact calculations of the [9,936 curved patches](investigations/refinement/README.md) give a mean full area between **5.288338993087123494677276** and **5.288338993087123494677277** per unit-volume cell. This is about nine millionths above 5.28833. It improves our earlier numerical upper bound without establishing an improvement over the smooth equilibrium.

| Question | What is established here |
| --- | --- |
| How much volume must a better foam move? | With one rigid placement the [vector fields](investigations/patchfields/fields.pdf) exclude 5.28833 at a volume disagreement of one part in two million or less. They also give a weighted estimate with independent placements. Both tests permit changes of neighbors. |
| Could many small insertions cooperate? | [At every common scale](investigations/partialsearch/README.md), retaining up to a unit of material in each old host and using the gaps for fresh chambers of volume at most 0.144 cannot improve the graded reference. The containment of the retained material is essential. |
| Can a different shape of film win with the same junctions? | The [graded construction paper](investigations/refinement/refinement.pdf) gives a lower bound of 5.288338907786260 for the specified labelled fillings with the junctions fixed. All film interiors may change. Allowing matched junctions to move by at most 0.0001, with each length at most 1.5 times the reference, still gives a lower bound above 5.28833. |
| Can small changes create new neighbors and win? | The [comparison allowing new contacts](investigations/tubes/README.md) gives at least 5.288332123409 if points stay within 0.00001 of their assigned old chambers, except on a set of density zero. Each old chamber can receive at most one unit of volume. Junction lengths are unrestricted. |
| Can local contact patterns fit together? | [A rigidity test](investigations/contactnets/README.md) forces A15 when the specified dodecahedral contacts form points, curves or surfaces under the paper’s geometric hypotheses. It leaves other exceptional patterns open. |
| What happens as dimension grows? | The [random lattice calculation](investigations/rays/README.md) gives the first correction to a typical cell’s area and a simultaneous bound on all its projections. A nonlinear deformation lowers the area while preserving all volumes. |
| How local is the information in a contact graph? | Two [388-cell arrangements](investigations/alternates/README.md) have identical counts of all oriented neighborhoods through two wall crossings. Their certified areas differ. Counting three crossings distinguishes them. This tests the constructed surfaces. |
| Can changing neighbors make a difference? | With the same cell and face counts the [30-cell crossing](investigations/challengers/README.md) saves over 0.00130583 per cell against the parallel arrangement. The 122-cell comparison detects a difference even when nine kinds of labelled cell boundaries match in number. Neither beats the graded construction. |
| Can we approximate the value against all nonperiodic rivals? | [Two distances](investigations/sampling/sampling.pdf) gives a finite test at any positive accuracy. Its endpoints use only observable graph minima. The [arithmetic example](investigations/sampling/README.md) solves a coarse graph on every sufficiently large even period and on the infinite grid. These discrete cubes do not minimize Euclidean area. |

## The global question in a finite cluster

Imagine cutting a finite group of bubbles out of space. Count each interior wall twice and each exposed wall twice. Divide by the volume inside. **The infimum of this ratio over all finite clusters with each volume at most one is exactly the unrestricted Kelvin value.** The proof inserts randomly translated copies of the cluster, keeps track of the exposed walls, and restores exact volumes using a sparse set of distant cubes. The construction permits disconnected cells.

This gives a precise test of a candidate value. Allocate the area of every shared wall between the two cells it touches. If every cell can receive the required amount simultaneously in every finite cluster, the value is a lower bound. If the allocation fails, a minimum cut identifies a finite collection of cells that defeats it. [Theorem 6.1 and the allocation criterion](output/pdf/Collective-stability.pdf#page=16) give the details.

The current unrestricted bounds, in full area per unit volume, are

$$
5.180253 < K_3 \le 5.288338993087123494677277.
$$

At any point, run a clock for each nearby cell. The clocks compete for a single win. Their winning probabilities must equal the masses assigned by the sampling rule. The [first rule](investigations/gaussian/README.md) uses constant rates and gives 5.09111. [A growing radius](investigations/multiscore/README.md) raises the bound to 5.172. The [table](investigations/transportclock/transport.pdf) chooses a different distribution of radii at each time and crosses 5.17881.

Changing only the clock schedule has a [certified ceiling of 5.19681](investigations/adaptive/README.md) under the two specified ball constraints at every Gaussian scale. This ceiling applies to the method. Improving the lower bound beyond it requires more geometric information or a change to the comparison.

The extra gain comes from two geometric facts. We can [change the spatial distribution](investigations/transportclock/radialmap.pdf) if we account for the effect on every surface normal. And although a ball gives the most favorable score for one cell, an entire foam of balls cannot fit together. A [quantitative inequality](investigations/assignment/README.md) forces a positive average loss. Explore **Bounds** in the atlas to see which radii matter at each time.

An independent route uses [tensor transport](investigations/stronger/tensor.pdf), [joint estimates](investigations/stronger/joint.pdf) and [jumps across walls](investigations/stronger/prices.pdf). The [cubic flux](investigations/cubic/README.md) gives a weaker global bound above 4.933, with a sharp local coefficient proved in Lean.

For a cluster cut out of space, retaining the [exterior contribution](investigations/gaussian/outside.pdf) rules out a ratio of 5.288339 or less for total volume up to **19,683**, with each chamber of volume at most one. Identifying opposite faces of a periodic block removes that exterior. The cutoff gives no minimum period.

| Read further | What changes |
| --- | --- |
| [How much of a graph has to be searched?](investigations/sparse/README.md) | Thin slabs separate regions that can be optimized independently once the names of the boundary pieces and their volume budgets are fixed. Using the companion rate estimates, time for interval width $\varepsilon$ is bounded by $\exp(O(\varepsilon^{-4}))$. The full search remains impractical. |
| [Capped and periodic volumes](investigations/gap/README.md) | Pooling pieces from different windows gives converging finite bounds on the periodic infimum as well. The two infima might agree. An abstract example identifies the limitation of an argument using volume costs alone. |
| [When a single cell forces the pattern](investigations/adjacency/README.md) | In a specified class of two cell types, three locally isolated dodecahedral neighbors of one barrel force the A15 structure throughout the simply connected lift. An assembly of barrels alone grows too quickly to be periodic in three dimensions. |
| [How to recover a junction](investigations/interior/README.md) | Using the corrected curve as the coordinate recovers the same 128 signed edge bounds without requiring the size of the correction as input. Weighted derivative and existence assumptions remain. |
| [Finite weighted graph](investigations/correlations/chords.pdf) | A graph partition problem brackets the unrestricted value at any prescribed accuracy. The number of vertices grows polynomially in inverse accuracy. The minimization itself can be exponential. |
| [Why the ball fails](investigations/correlations/obstruction.md) | An explicit test on 3,079 coplanar points excludes the overlap probabilities of a ball for every genuine random partition, even though those probabilities pass all homogeneous linear cut tests. |
| [Volume penalty](investigations/profile/profile.pdf) | A sufficiently large fixed price for excess volume gives a capped minimizer with bounded chamber diameters. Sparse completion restores unit volumes while losing the uniform diameter guarantee. |
| [Periodic comparison](investigations/profile/alternatives.pdf) | A positive gap between periodic and unrestricted infima would force deviations from separate concavity in a large family of finite cluster profiles. Whether there is such a gap remains open. |
| [Rounding volumes](investigations/profile/rounding.pdf) | A periodic transport corrects many chamber volumes simultaneously. The error left after pressure work is bounded by the sum of squared volume changes times a fixed constant under the stated geometric bounds. |
| [Exchange of volume](investigations/profile/saturation.pdf) | If an optimal capped foam has infinitely many undersized cells, the wall normals seen from each such cell must pass a strict angular test. |
| [Cubic competitors](investigations/lattices/README.md) | A 40-cell example with two kinds of cells misses the target. Two whole families of rotating pairs cost more area in the flat model away from zero tilt. |
| [Uniform pressure estimates](investigations/profile/uniform.pdf) | In dimension two and above, the pressure bound for Euclidean minimizing clusters depends only on dimension and the smallest volume. The number of chambers can grow. |
| [Periodic volume penalty](investigations/profile/periodic.pdf) | A charge for volume mismatches of both signs characterizes the periodic value itself. Equality with the unrestricted value remains open. |
| [Line defects](investigations/defects/README.md) | Exact tests cover 108 matchings of a cube and nonrepeating line arrangements. Interior films may change freely under the specified trace or thin-layer conditions. |

## Explore the geometry

For offline use, unzip the [atlas](https://github.com/nazeeh111/open-physics/raw/refs/heads/main/problems/kelvin/output/Kelvin-Atlas.zip) and open `Kelvin-Atlas.html` in a browser. It runs offline with no server or installation. A [single HTML file](visual/Kelvin-Atlas.html) is also included in the source tree.

| In the atlas | Try this |
| --- | --- |
| **Geometry** | Separate the eight cells, rotate the block, then select a gold cell. Locate a wall shared with a turquoise neighbor. |
| **Waves** | Lengthen the wave. Nearby blocks move almost together. Watch how little one block changes relative to the next. Motion is exaggerated. |
| **Stacks and Layers** | Choose Dodecagon turns and compare the two 388-cell foams through two walls, then three. In Layers, test the cost of joining different local arrangements. |
| **Bounds** | Compare Fixed, Balanced and Transport. Drag a point across the 50 rows of the clock table. Then move the frequency away from a symmetry line and inspect the allowances between the tests. |

## What changes when the period grows?

Translating the entire foam costs nothing. A long wave resembles such a translation in every small region, so a fixed positive bound on the cost of the displacement itself would fail. The quantity that survives is the **change of displacement between neighbors**. On each shared wall, the two volume changes cancel before we estimate the remaining error.

The [outer frequency calculation](proofs/zone.md) keeps three measurements per edge and checks 129 nodes. The [inner calculation](proofs/directions.md) separates the three translations before they become singular and checks 79,439 direction–radius pairs. Analytic inequalities control the gaps. A positive sample at each node alone would leave infinitely many possible instabilities.

| Question | Result | Scope |
| --- | --- | --- |
| Can arbitrarily large repeats help? | [The spectral comparison](proofs/directions.md) and [nonlinear estimate](proofs/strain_uniform.md) give positive constrained second variation at nonzero frequency and a nonlinear neighborhood independent of period. | Conditional on the smooth inputs. The zero modes at frequency zero are translations. |
| Can cells change neighbors? | [Selection](proofs/selection.md) and [lattice changes](proofs/affine.md) permit local topology changes, small shears and even unbounded slow drift. | Conditional. After a small deformation, labelled volume disagreement must be small in **every unit ball**. This excludes distant competitors. |
| What can be checked without the smooth equilibrium? | A [rational partition](proofs/witness.md) with exact unit volumes, plus local results for [flat cells](proofs/flat.md) and [quadratic walls](proofs/quadratic.md) at every period. | Model stability applies within the specified spaces of deformations. |
| Can a locally attractive pattern fill space? | [Two incompatible walks](proofs/assembly.md) obstruct a mixed configuration. [Infinite layer sequences](proofs/laminate.md) give an explicit cost of defects. | Restricted incidence or junction assumptions are essential. The [133 numerical trials](results/stacks.jsonl) are exploratory. |
| What reaches arbitrary partitions? | The [time-dependent comparison](investigations/transportclock/README.md) gives a lower bound above 5.180253. The [finite reduction](proofs/finite.md) brackets the infimum to any positive tolerance in principle. | Countable, possibly disconnected unit-volume regions. Exact equality remains unresolved. The general reduction is computationally expensive. |

The area normalization counts each physical wall twice, once for each adjacent cell. The stability calculations use the physical energy counting each wall once.

## Check the result

Extract the [research archive](https://github.com/nazeeh111/open-physics/raw/refs/heads/main/problems/kelvin/output/Kelvin-research.zip) and enter `kelvin/`, or use `problems/kelvin/` in a checkout. Start with the file identities and the outer interpolation cover.

```sh
python3 -B verify.py --hashes
python3 -B proofs/grid_boxes.py
python3 -B checks/extended.py
```

The second command should report **84 boxes, 129 distinct nodes and 6,566 terminal subcubes**. It checks the cover and its margins. The full arithmetic replay also checks the matrices at the nodes. The third command tests the newer graph, layer and geometric calculations. See the reproduction guide for the longer proofs.

[Reproduction guide](REPRODUCE.md) · [Verification record and corrections](reviews/README.md) · [Full replay log](results/replay.txt) · [Lean proofs](formal) · [Data provenance](references/jeong.md)

This is an AI-assisted research draft from [Open Physics](https://github.com/nazeeh111/open-physics). Separate automated readings and computations are documented in the verification record. The argument has not undergone external peer review. To cite a specific calculation, include the Git commit and the relevant proof or data file.
