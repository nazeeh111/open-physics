# Lean 4 coverage for the all-rank inequality

[Paper](../paper/cover.pdf) · [Analytic and finite verification](../checks/cover/README.md) · [Acceptance file](CoverAcceptance.lean) · [Axiom report](cover-axioms.txt)

**Partial formalization.** The formal conclusion is a theorem about complex matrices of order six, their partial traces and the two actual Born tables. The [fair and supporting-plane regions](Sector.md) have unconditional sign and equality theorems at every rank. The [two information estimates](Information.md) and [signed matrix trials](Trials.md) are also proved. [ComparisonInputs](CQC/ComparisonInputs.lean) takes four inputs covering three regions. The unrestricted sign, quantitative and relative bounds, and equality characterization remain conditional on these comparisons. See [Comparisons](Comparisons.md) for the precise implications, reductions and remaining work.

The [small-square](SmallSquare.md), [cap](Edge.md) and [rectangle](Comparisons.md) proofs supply [ThreeEstimates](CQC/ThreeEstimates.lean) under the new hypotheses. The two cap comparisons have [Weyl coordinates](Weyl.md). The [Gram](Gram.md) and [coefficient](Ledger.md) modules check positivity and polynomial cancellation for explicit witnesses.

The original four-field interface below remains available for reuse. The supporting-plane field now has a proof. Each proof guide includes its own acceptance checks, transitive axiom audit and credits.

## Reproduce the build

From this directory, use the pinned Lean 4.19.0 toolchain, Lake manifest and Mathlib dependencies. Build the original reduction and the later entry modules.

```sh
lake build CQC.CoverGram CQC.CoverDisk CQC.CoverWeights CQC.CoverReconstruction
lake build CQC.ThreeEstimates CQC.TrialCap
lake build CQC.ComparisonInputs CQC.BoxUnrestricted CQC.BoxBounded CQC.BoxTail CQC.ScaleSum
lake build CQC.GramLift CQC.WeylRecords CQC.GramPlan
for entry in Axis Sector Testing Trial Small Edge Weyl Gram Ledger Check Comparison Box
do
  stem=$(printf '%s' "$entry" | tr '[:upper:]' '[:lower:]')
  lake env lean -DwarningAsError=true "$entry"Acceptance.lean > "$stem"-check.txt || exit 1
  cmp "$stem"-check.txt "$stem"-axioms.txt || exit 1
done
lake env lean -DwarningAsError=true CoverAcceptance.lean > cover-check.txt
cmp cover-axioms.txt cover-check.txt
python3 -IB ../checks/cover/verify.py --lean-data
```

The last command regenerates the two finite data modules from a fresh extraction of the paper archive. The original cover acceptance file requests the axioms of 270 theorems across 32 modules and two earlier Gram implications. The four additional acceptance files check a further 39 declarations. Dependencies in the report are subsets of `propext`, `Classical.choice` and `Quot.sound`. The cover calculations use `decide +kernel`. There are no admissions, new axioms or native decision procedures.

## What the main implication says

In [CoverReduction](CQC/CoverReduction.lean), `CQC.Cover.Application.inequality_from_regions` takes a proof of `Application.Inputs`, the local unbiasedness conditions and the state hypotheses. It proves

```math
I(Q_A:Q_B)+I(R_A:R_B)\le S(\rho_A)+S(\rho_B)-S(\rho_{AB})
```

in bits. [CoverState](CQC/CoverState.lean) defines `State` as positive semidefiniteness and trace one. A `Setting` is a pair of unitary frames. The squared moduli of all entries of the two local change-of-basis matrices must be $1/2$ and $1/3$. The sign uses classical Shannon mutual information of the tables and spectral von Neumann entropy of the three matrices.

Write $x\le z$ for the absolute qubit means, $a^2,b^2$ for the corresponding conditional-mean variances and $V=z^2a^2+x^2b^2$. The unit conversion is $G=(\ln 2)G_2$. Each field of `Application.Inputs` imposes an estimate $G\ge kV$ on **positive definite** states.

| Field | Required estimate and origin in the paper |
|---|---|
| `small` | $k=1/4000$ on $0\le x\le z\le 1/5$ from Appendix B. |
| `cap` | $k=1/500$ for positive means in the open disk with $z\ge1999/2000$ from Appendix C. |
| `boxes` | $k=1/400000000$ for positive ordered means in the open disk, on each closed rectangle appearing in the verified chains. Sections 4–8 supply these estimates. |
| `plane` | $k=10^{-14}$ in the ordered open disk above and to the right of any corner satisfying the explicit displaced test `Margin.margin`. Proved by [Plane.regional](CQC/PlaneRegion.lean) using Sections 2, 3 and 8.5. |

From these inputs, `quantitative_from_regions` proves $G\ge10^{-14}V$ for arbitrary rank. `relative_from_regions` gives Corollary 8.3. The conditions are hypotheses of implications and have no global declarations as axioms. An audit of axiom use does not establish the hypotheses.

## Formalized deductions

- [Spectrum](CQC/CoverSpectrum.lean) proves that different spectral resolutions give the same entropy, including at multiplicities. [Boundary](CQC/CoverBoundary.lean) treats continuity at zero masses. A column of mass zero contributes zero to the conditional second moment.
- [Axes](CQC/CoverAxes.lean) and [Basis](CQC/CoverBasis.lean) derive the disk constraint and variance nonnegativity. For the global estimate Lean uses a path toward the maximally mixed joint state. Both means may change. The paper also needs a fixed-marginal path when passing *local* estimates to lower rank.
- [Motion](CQC/CoverMotion.lean) and [Fair](CQC/CoverFair.lean) rotate the qubit frames through mutually unbiased pairs to handle a single zero mean. [Relative](CQC/CoverRelative.lean) bounds the two classical informations by variance terms when both means are strictly below one.
- [Geometry](CQC/CoverGeometry.lean) and [Data](CQC/CoverData.lean) verify that the ordered region is covered by chains of rectangles and the supporting region. [Log](CQC/CoverLog.lean), [Numerics](CQC/CoverNumerics.lean), [Corners](CQC/CoverCorners.lean) and [Plane](CQC/CoverPlane.lean) bound the integral signs and propagate them by a single crossing of weights. [Margin](CQC/CoverMargin.lean) and [MarginData](CQC/CoverMarginData.lean) check all 129 shifted corners. This proves geometric coverage, conditional on the inequalities being valid where used.
- [Gram](CQC/CoverGram.lean), [Weights](CQC/CoverWeights.lean) and [Disk](CQC/CoverDisk.lean) prove individual algebraic implications, including the bordered square completion, two-moment test and determinant bounds. They do not read or verify the full Gram and interval witnesses.

## Equality

[Gibbs](CQC/CoverGibbs.lean), [Marginals](CQC/CoverMarginals.lean), [Transition](CQC/CoverTransition.lean) and [Product](CQC/CoverProduct.lean) prove subadditivity and its exact equality case using the squared overlaps between a joint eigenbasis and a product of marginal eigenbases. The proof includes zero eigenvalues. The statement `biased_equality` uses the four regional estimates to exclude nonproducts with two nonzero means.

[Simultaneous](CQC/CoverSimultaneous.lean) constructs a common eigenbasis of the commuting qutrit matrices. [Scores](CQC/CoverScores.lean) and [Record](CQC/CoverRecord.lean) identify the entropies and both tables, even with coherences within repeated-score spaces. In [Equality](CQC/CoverEquality.lean), `sufficient_equality` proves zero gap for products and either orientation of a record.

[Three](CQC/CoverThree.lean), [Commute](CQC/CoverCommute.lean) and [Anticommutation](CQC/CoverAnticommutation.lean) prove the dimension-three step on page 29. If $C,E$ are real diagonal in their respective unbiased bases, $T$ commutes with both and $T(CE+EC)=0$, then $TC=0$ or $TE=0$. [Reconstruction](CQC/CoverReconstruction.lean) derives the record form from the saturation identities in Section 9. The [axis argument](CQC/AxisConclusion.lean) now supplies the full equality classification whenever a qubit readout is fair. For two biased readouts, strictness away from products follows from the quantitative estimate.
