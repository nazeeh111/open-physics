# Verification record

The [joint replay](../results/replay.txt) ran all arithmetic groups in 12,702.3 seconds on a busy machine. It compared the finite checks with their reference outputs. Readers can [run the same commands](../REPRODUCE.md) from an extracted copy. A hash match establishes file identity. A successful execution establishes the tested finite statements subject to the correctness of the verifier.

Separate automated readers received fixed sets of files and checked specific questions. Their most important findings and the ensuing changes are collected below. Some calculations were reimplemented, others were read or replayed, and some independent reruns were incomplete. These are AI-assisted technical checks. There has been no independent human peer review. A reader of an earlier draft did not thereby review a repair.

## The construction

**Area and volume.** A separate reconstruction used all eight sites to recover 552 oriented fans and the corrected lifted traces. A power expansion gave both cell volumes exactly one. Checking the two degree-16 Bernstein polynomials directly gave a minimum coefficient of about 0.00389739. Newton interpolation and exact integration reproduced both integer endpoints in [the primary calculation](../results/curved64.txt). A transformed eleven-point Gauss rule in each coordinate gave 5.2883389934192094, a numerical cross-check only.

A wording error in an early transcript described a positive lower bound for the radial Jacobian at the apex. The [proof](../proofs/witness.md) and transcript now name the two positive scalar triple products. The radial Jacobian has an additional factor equal to the square of the radial coordinate. It vanishes at the apex. Both degrees four and six were replayed.

The [separate implementation](../checks/area.md) in this release uses unweighted geometric incidence, symbolic control labels and positive rational quadrature with checked moment errors. It obtains a tighter interval. It can be replayed from the released coordinates independently of the primary verifier.

**Deliberately damaged inputs.** The [mutation checks](../checks/mutations.py) require rejection of a unit change to one integer control at a seam, an indefinite matrix, a false cycle slope and a reversed edge. These tests exercise the real data paths. They cannot establish the absence of all possible verifier defects.

## What constrains distant competitors

**Contact and angular transport.** The contact review examined the use of the weighted double bubble, polyhedral approximation and transport in the original articles cited in [the derivation](../proofs/contact.md). A later review recomputed the radial and tangent bounds in [the angular step](../proofs/angular.md) separately. It could not independently recheck those source papers. The estimates still rely on the published theorems.

**Finite reduction.** The [window proof](../proofs/finite.md) was checked mathematically. Its sparse completion uses disconnected labels whose diameters may grow. The [small program tests](../checks/window.py) exercise finite examples. No execution near the target resolution is claimed.

## Models, defects and assembly

**Plane faces.** A separate expansion checked the unsymmetrized local coefficients. The proof now specifies the translation action and the verifier includes the pressure comparison. The [lattice argument](../proofs/planar.md) now gives a slowly varying zero-mean example explaining the need to control differences between neighbors. The 38-dimensional calculation was replayed in the main suite. A separate rerun was interrupted.

**Quadratic films.** One directional computation was checked separately. The [constants check](../checks/constants.py) also verifies every frame used for the nonlinear estimate. The largest corner derivative sum is 10. Frame orthogonality costs a factor of two, within the relaxed constant 24. The [revised statement](../proofs/quadratic.md) spells out the nonperiodic volume and lower-limit conventions.

**Closed walks.** The central element belongs to the Heisenberg subgroup. The larger group also contains orientation reversals that invert the vertical motion. The [proof](../proofs/assembly.md) specifies the subgroup. The original enumeration was replayed, while a separate attempt to repeat the entire enumeration independently was incomplete.

**Infinite sequences.** Rebuilding cells by clipping half-planes checked the layer calculations. The [proof](../proofs/laminate.md) now specifies the handling of the transverse boundary. The area inequality requires the stated geometric restrictions. A cycle inequality for a fitted response alone cannot exclude a physical foam.

**Frequency limits.** [Locality](../proofs/locality.md) and the [continuum discussion](../proofs/continuum.md) specify the sign convention at a zero infimum and exhibit why loss of rank can matter. A rational trace of one half cannot be a root of unity plus its inverse. Thus a constraint can change rank at a frequency absent from every finite cover.

## The conditional smooth argument

**Terminal edges.** A separate derivation exposed a missing factor of the reciprocal length in the inverse metric on a terminal triangle. After the repair, [the corrected tip calculation](../proofs/tip.py) agreed with the separate computation and had digest `fbfd941553b1e079f8e982e634f7fa7b86039bc5cabca851e604f0825ba6ec68` for the checked local data. The [doubled-period bound](../proofs/double.md) and all subsequent comparisons use the corrected formula.

**Long waves and the full cube.** The [long-wave argument](../proofs/acoustic.md) rescales translations before estimating mixed terms. The argument now identifies the source of the gradient distortion bound, uses modulus squared for complex fourth moments and includes the relative error in the area checks. The earlier axial calculation is a useful comparison. Its separate standalone review did not yield a verdict. The subsequent review of the entire cube found that a call site in the radial code still used a subtraction close to parallel directions. The [current implementation](../proofs/directions.cpp) computes *both* lengths from exact integer squared ratios and checks the parallel and orthogonal cases. The complete replay returned [79,439 successful tests](../results/radial.txt) and minimum protected pivot 16122862897330 divided by 70368744177664. This is an arithmetic diagnostic. It is not a physical eigenvalue.

A fresh outer run also identified a missing prefix in the recorded output. The replay now requires the concatenation of the [local matrices transcript](../results/grid-local.txt) and [129 node checks](../results/grid.txt). The [interpolation proof](../proofs/zone.md) and [directional argument](../proofs/directions.md) are essential between nodes. The revised executables were replayed in the main suite. External geometry was not reconstructed by the reviewer.

**Nonlinear matching.** A tangential change of coordinates on a fixed wall can have positive derivative cost without changing the partition. The [nonlinear argument](../proofs/strain_uniform.md) constructs a specific rematching. Its estimates apply to that choice. The column extension and approximation argument are explicit. The smooth Jacobi formula without a singular term at the tips remains an assumption. Uniformity in the number of periods comes from measuring how neighboring translations differ.

**Local changes of topology.** The [selection proof](../proofs/selection.md) now distinguishes the preliminary marking from the rematching used in the inequality. A centroid estimate cuts the marking off on an unchanged exterior for the compact comparison. An error negligible after dividing by volume would still invalidate a fixed compact comparison. The observation-center restriction in that proof is explicit.

**Lattice changes and nonperiodic drift.** The [affine extension](../proofs/affine.md) uses recentering and a covering argument to allow arbitrarily moving observation centers. The second variation of wall area uses the tangential derivative of the trace. Ambient derivatives are used almost everywhere for volume. A Lipschitz displacement proportional to distance from a wall illustrates why the distinction matters. The argument requires uniform local agreement after a small-strain marking. It gives no rigidity from equality of densities on the infinite lift.

## Outside the checks

The [source audit](../references/jeong.md) records what was taken from the December preprints. The full interval construction and existence proof of the reference equilibrium have not been independently rebuilt. The [Lean modules](../formal) verify specific algebraic implications only. The unrestricted minimum, global rigidity and a construction below 5.28833 remain open here.

## Later exact comparisons

A fresh reader reconstructed the 6,400 radial bounds in the stronger [transport comparison](../paper/tex/transport.tex) from six direct divergence evaluations per radius and exact cubic extrema. Its integral upper bound was about 0.000000000856 smaller than the one retained. The latter still left a positive contradiction margin of 0.0017316015 at relative deficit 1/195. The [source audit](../investigations/sources/audit.md) checked the original weighted-bubble, transport and polyhedral density results. The additional [finite-cluster step](../paper/tex/finiteclusters.tex) keeps the unpaired boundary faces. A review identified that this required an explicit explanation for unions with holes. The proof now counts the paired and unpaired traces separately. The independent rounded threshold for the isolated test was 1402.3114852.

The [graph method](../investigations/correlations/README.md) was checked separately through the six-chord argument, convolution moments, volume repair, positivity of the mixed kernel and the finite obstruction. A later [exponent refinement](../investigations/correlations/sharp.md) is distinct. In the cut-cone assertion the inequalities must be homogeneous **linear** inequalities. This qualification has been added. The [full replay](../results/multicut-run.txt) includes the A15 voxel example.

The initial [volume penalty proof](../investigations/profile/profile.tex) omitted two countability steps when pasting into finite tori. The revised argument merges absent names and separates remote recipients before batching new small-volume pieces. The exterior correction was read separately under the preceding compactness and penalty estimates. An example now makes the cap and volume denominator explicit. Existence of a uniformly bounded capped partition by this argument does not assert a uniform bound on diameters after exact volume completion.

For the [three-direction defects](../investigations/defects/README.md) independent clipping matched 600 site volumes and 2,820 oriented faces. All 1,470 compatible ordered neighbor pairs agreed on boundary footprints. The area tests also considered 33,919 ordered changes of label across 748 facets. The extension without individual volume constraints requires a finite or countable measurable partition. Uncountably many singleton labels could invalidate a merging step. The scope is now explicit.
