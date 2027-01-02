# Recent work on Saari’s conjecture

This project studies the scalar moment of inertia of Newtonian point masses in an inertial center-of-mass frame. The assumption is exact constancy on a real interval. An amended potential, a restricted problem with a massless particle and a symmetry condition on the configuration lead to different claims.

## January 2027

**Two mass values in affine dimension $N-2$.** Liu and Liu’s [January 1 Hexagon preprint](https://hexagonmath.org/2701.00186v1) addresses finiteness of Dziobek central configurations for positive masses taking at most two values. It uses the coefficients of the unique affine dependence, also called Gale coordinates, to study families of shapes. In physical dimension three the full-dimensional case of this result has five bodies. Its hypothesis of central force balance differs from constant scalar inertia on a trajectory. The date and summary refer to the posted preprint. We have not independently verified its proof. In the [five-body argument](notes/affine/five.md) we fix the affine dependence, allow arbitrary positive masses and impose the equations of motion. The [extension to more labels](notes/affine/fixed-affine.md) fixes the whole space of affine relations.

## December 2026

**Mitra and Cao.** The [December 1 preprint, revised December 7](https://arxiv.org/abs/2612.01111v2) concerns **four equal masses in a fixed plane**. Its use of the complex closure of distances is particularly relevant here. The planar Gram determinant vanishes throughout the motion. In space a tetrahedron can have a nonzero determinant, which leaves an extra possible dimension. An isolated coplanar instant cannot supply a polynomial identity on the whole motion.

**Illinois Saari Project.** The [project’s own account](https://saariproject.web.illinois.edu/), [positive-mass proof outline](https://saariproject.web.illinois.edu/proof-outline.html) and [source snapshot](https://github.com/am610/SAARI/tree/fee0cb5e09ac1836946ad67e22ab1bbdc9f90dca) distinguish the equal-mass planar theorem from the broader positive-mass planar manuscript. In that snapshot, [EqualMassTheorem.lean](https://github.com/am610/SAARI/blob/fee0cb5e09ac1836946ad67e22ab1bbdc9f90dca/lean/Saari/EqualMassTheorem.lean) exports `saari_planar_four_equal_mass`. The general interface in [Spine.lean](https://github.com/am610/SAARI/blob/fee0cb5e09ac1836946ad67e22ab1bbdc9f90dca/lean/Saari/Spine.lean) has closure hypotheses including `FourBodyPositiveDimClosure` and `FourBodyJetClosure`. These are statements about the inspected source. We did not rebuild the external library. The [Lean project here](lean/README.md) is independent.

**Generic finiteness for any number of planar bodies.** [Kefeng Liu and Yangshanshan Liu, December 14](https://arxiv.org/abs/2612.21783) compare a vanishing distance with the leading powers of the masses. Their [Sections 2.4 and 3.1–3.3](https://arxiv.org/html/2612.21783v1) use a graph whose two vertex sets record orders in the two planar complex coordinates. We adapt that argument to [accelerating bodies](notes/continuation/force-cuts.md) by summing forces across a cut. The resulting theorem has a generic mass hypothesis. The [rotation estimate at a singular end](notes/continuation/hidden-rotation.md) uses an additional term for the rotating frame.

**Two fixed patterns.** The [Truth Mines contribution merged December 17](https://github.com/tomato414941/truth-mines/pull/740) studies planar configurations in a two-dimensional complex subspace. Complex multiplication permits in-plane rotation. Our [two-pattern argument](notes/two-modes.md) uses real label lists and allows the physical plane to move. The two restrictions have different meanings.

**A moving line.** Jandhyala’s [December 27 preprint](https://hexagonmath.org/pdf/2612.09343v1) concerns planar motion of at least five bodies with all but one on a moving line. It reports Lean verification for the part with an instant of total collinearity. Its imaginary-time argument motivates the [rank test for time reversal](notes/reversal.md). The [moving-line note](notes/moving-line.md) investigates the spatial assumption.

**Finiteness for six planar bodies.** Tejasvi Singh Tomar’s [December 28 preprint, revised December 29](https://arxiv.org/abs/2612.44272v2) concerns the finiteness of central shapes of **six bodies** in a plane for every positive mass vector. It uses higher terms of the energy at complex ends involving two distant clusters when the leading balance permits exceptional masses. The [author’s verification page](https://www.mefyi.com/papers/smale-6-six-body/) reports separate Lean kernel checks of the parts and programmatic checks of their assembly. We have not replayed that package. Finiteness concerns the shapes available for rigid rotation. A further argument is required to put an arbitrary constant-inertia trajectory among those shapes.

## A question from complex analysis

[Henri Cartan’s 1928 theorem](https://doi.org/10.24033/asens.786) controls sequences of nonvanishing holomorphic functions with one linear relation. See [Eremenko’s account](https://www.math.purdue.edu/~eremenko/dvi/cartan5.pdf) and the [September 2026 preprint by Eremenko, Xu and Zhang](https://arxiv.org/abs/2609.23674). In the [complex radius proof](notes/continuation/radius.md), positivity of every term at the real center selects the single-class conclusion of the classical theorem. The sharper planar bound uses [Bergweiler and Eremenko, Lemma 2.4](https://www.math.purdue.edu/~eremenko/dvi/radial-distr5.pdf#page=9). The exact gamma-function formula there evaluates to approximately 4.37687923.

## A control theory question

[Hermann and Krener](https://doi.org/10.1109/TAC.1977.1101601) study nonlinear observability. For the [scalar inertia problem](notes/observability.md) the relevant differentials come from repeated time derivatives of one fixed output. The questions are whether a specific consecutive list works at every fixed mass vector on a generic set, and what happens on the exceptional set. The [new spatial examples](notes/spatial-contact.md) have full local rank even though the first change in inertia comes very late.

## Rotating centers and a mass hierarchy

[Zhou’s November 2026 preprint](https://arxiv.org/abs/2611.33570) addresses stationary points and constant amended potential in the planar circular restricted problem. Our [planar argument](notes/restricted/restricted-plane.md) adapts the complex zero method to a finite sum of polynomial multiples of exponentials. The [spatial argument](notes/restricted/collinear-centers.md) permits a massless particle off the plane with the centers on a rotating line through the rotation center. Its observed quantity includes the **full squared radius**, including height. The spatial Jacobi potential uses squared distance to the axis. The distinction is required by the change of scalar inertia when a small positive mass is added.

The [ordered-mass paper](paper/hierarchy.pdf) uses these test-particle statements to study systems of positive masses. Its assumptions on mass ratios and separation are given in the [proof guide](notes/restricted/README.md).

## Other points of comparison

- [Moeckel’s three-body theorem](https://doi.org/10.3934/dcdss.2008.1.631) uses algebraic methods to settle the Newtonian three-body case. [Partially rigid motions](https://arxiv.org/abs/2407.17812) studies constraints on mutual distances.
- [Chenciner’s Lagrange reduction](https://arxiv.org/abs/1111.1334) explains the relation between Gram variables, rotations and the equations of motion. [Montgomery’s oscillation theorem](https://arxiv.org/abs/1811.00608) addresses coplanarity under zero angular momentum.
- [Diacu, Pérez-Chavela and Santoprete](https://arxiv.org/abs/0909.4909) cover collinear motions.
- [Tibboel’s withdrawal notice](https://arxiv.org/abs/2212.09718v7) identifies an earlier proposed general proof as incomplete.
- The quantitative [contact bound](notes/contact.md) uses the multiplicity and polar arguments in [Binyamini’s paper](https://arxiv.org/abs/1406.1858). Its application to the reduced Newtonian chart is explained here separately.

The [spatial four-body proof map](notes/geometry/README.md) states precisely what the current proposal adds and where review is most useful. This is a reading guide to the results used, without a priority claim.
