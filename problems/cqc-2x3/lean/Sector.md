# Complementary correlations in the fair and supporting-plane regions

[Full preprint](../paper/cover.pdf) · [Original Lean reduction](Cover.md) · [Fair-case checks](AxisAcceptance.lean) · [Sector checks](SectorAcceptance.lean)

**Partial Lean proof.** The [matrix statements](CQC/PlaneRegion.lean) use complex density matrices, partial traces, Born probabilities and entropies in bits. In the domains below no input certificate or unproved entropy inequality is assumed. The [three-estimate implication](CQC/ThreeEstimates.lean) records the other regions. The [closed cap](CapBoundary.md) now has a separate proof, and [Tiles](Tiles.md) describes the remaining inputs.

## What is proved

Write $q,r$ for the signed differences between the two qubit outcome probabilities and $x=\min(|q|,|r|)$, $z=\max(|q|,|r|)$. The deficit in bits is the quantum mutual information minus the sum of the two measured mutual informations. Each sign theorem below requires the two qubit frames to be mutually unbiased. The two qutrit frames can be arbitrary.

* [Fair readout](CQC/AxisConclusion.lean). If $x=0$, `fair_information` proves nonnegativity for every rank. With both pairs unbiased, `fair_classification` proves the equivalence between zero deficit and being a product or an exact record in either setting. The [record predicate](CQC/CoverEquality.lean) permits coherence within a repeated-score space.
* [Supporting plane](CQC/PlaneRegion.lean). Let $(x,z)$ dominate a corner $(a,b)$ satisfying [the displaced margin test](CQC/CoverMargin.lean). Then `Plane.quantitative` bounds the deficit in nats below by $10^{-14}(r^2 V_Q+q^2 V_R)$, where $V_Q,V_R$ are the variances of the two conditional qubit means. `Plane.inequality` gives the requested inequality in bits. `Plane.equality` proves that only products have zero deficit here, for every rank. For example, $x\ge 13/20$ and $z\ge 33/50$ suffice. The [acceptance test](SectorAcceptance.lean) checks the corner $(0.64467174,0.66)$ and rejects a corrupted proposed lower bound for its displaced radius.
* [Full application](CQC/ThreeEstimates.lean). `Plane.regional` supplies exactly the plane field of the original four-field reduction. `Application.all_from_three` deduces the quantitative bound, the sign and both directions of equality from the small square, cap and comparison rectangles. In particular, geometric coverage alone cannot discharge the remaining three assumptions. The paper supplies a separate analytic and computer-assisted argument for these estimates.

## Proof map

The [qubit rigidity theorem](CQC/AxisZero.lean) proves a saturation dichotomy for a finite ensemble. The correction loss and recovery constraints apply to each subnormalized row, including rows of trace zero. [The crossed estimate](CQC/AxisCross.lean) uses the two complementary groupings of a product table. At equality either the marginal is diagonal in the other qubit frame or the input is a product. [Label recovery](CQC/AxisLabel.lean) identifies the pinching as a record. [Joint recovery](CQC/AxisJoint.lean) and the [factor identities](CQC/AxisFactor.lean) invoke the qutrit anticommutation obstruction.

For the other region, [Bloch coordinates](CQC/PlaneSpin.lean) retain the phase of an arbitrary complex change of basis. The [entropy formulas](CQC/PlaneLaw.lean) apply even to a zero conditional block. [Projection](CQC/PlaneProjection.lean) gives a planar lower bound at the actual Born tables after dropping the third coordinate. A direct [unit-circle argument](CQC/PlaneCircle.lean) shows that both informations and variances vanish when $x^2+z^2=1$.

The [integral test](CQC/PlaneSector.lean) yields a strictly ordered gradient. A [quadratic estimate](CQC/PlaneHessian.lean) uses the inverse radial form. The [stationary-point proof](CQC/PlaneStationary.lean) follows the level of the first gradient component and controls the last crossing of the second. The [closed disk](CQC/PlaneCost.lean) and [rim](CQC/PlaneRim.lean) arguments avoid differentiation at a pure state. [Global support](CQC/PlaneSupport.lean) includes equal biases by continuity. [Moving the tangent](CQC/PlaneSlack.lean) and [averaging in both orders](CQC/PlanePricing.lean) give the stated coefficient.

## Replay

Use the pinned Lean 4.19.0 project and its Lake manifest. From this directory run

~~~sh
lake build CQC.ThreeEstimates
lake env lean -DwarningAsError=true AxisAcceptance.lean > axis-check.txt
cmp axis-check.txt axis-axioms.txt
lake env lean -DwarningAsError=true SectorAcceptance.lean > sector-check.txt
cmp sector-check.txt sector-axioms.txt
~~~

The [fair-case](axis-axioms.txt) and [sector](sector-axioms.txt) transcripts check the transitive axiom dependencies. The only ones reported are `propext`, `Classical.choice` and `Quot.sound`. A conditional theorem can pass an axiom audit, which is why the acceptance files also check its type and exhibit the regional arguments explicitly.

## Sources and contributions

The mathematical sources are sections 1–3, 8 and 9 of the [all-rank manuscript](../paper/cover.tex), the earlier [fixed-marginal paper](../paper/complementary.tex) and the [recovery argument](CQC/RecoveryEnsemble.lean). The fair-readout inequality is a projective special case of Zhang and Qian’s [Theorem VI.1 in arXiv 2608.14806v4](https://arxiv.org/abs/2608.14806v4).

Nazeeh Abdul-Hadi directed the investigation. Codex developed and tested this formalization. The companion formalization supplied `CoverCoordinates`, `CoverReadout`, `CoverEnsemble`, `CoverSlices`, `CoverMatrixPinch` and `CoverConditional`. The spectral development here supplies the `Axis` modules, the supporting-plane chain from `PlaneSpin` to `PlaneRegion`, and the three-estimate application. The sources share the repository’s earlier Lean development. These checks do not constitute external review of the preprint.
