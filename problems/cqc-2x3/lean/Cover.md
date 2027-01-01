# Lean 4 coverage for the all-rank inequality

[Six-page guide](../paper/reader.pdf) · [Paper](../paper/cover.pdf) · [Analytic and finite verification](../checks/cover/README.md) · [Acceptance file](CoverAcceptance.lean) · [Axiom report](cover-axioms.txt)

**The paper proves the inequality for all complex qubit–qutrit states.**
The [computer-assisted proof](../paper/cover.pdf) includes mixed states
of every rank. Its [integer calculations](../checks/cover/README.md) can
be replayed separately. The Lean proof covers the following steps.

| Step | What Lean proves |
| --- | --- |
| [State and measurements](CQC/CoverState.lean) | The inputs are a positive semidefinite trace-one matrix of order six and local bases with squared overlaps $1/2$ and $1/3$. The conclusion compares the two ordinary measurement tables with the joint state and its partial traces. |
| [Fair and supporting-plane regions](Sector.md) | The sign and the equality classification hold at every rank under the stated conditions on the means. |
| [Small square and cap](Regions.md) | The sign and classification also hold if the larger absolute qubit mean is at most $1/5$ or at least $1999/2000$. This uses [ten square comparisons](SquareProof.md) and [two endpoint inequalities](CapProof.md). |
| [Fixed comparisons](FixedComparisons.md) | All 77 qutrit matrix inequalities needed for the rectangle argument hold. Those proofs can be reused wherever a rectangle calls for the same comparison. |
| [Qubit purity](Selection.md) | For every choice of local bases the [Lean theorem](certificates/CQC/RadialClosedRelease.lean) adds a gap of $10^{-10}I_Q I_R$ in bits if the sum of the squared qubit eigenvalues is at most $0.56412823667516485$. |
| [599 checked addresses](Selection.md) | Lean verifies both tests for 599 distinct rows, including [all 481 U rows](certificates/CQC/ClosedRows1272To1753.lean), and the [equivalence for the remaining 1,154](certificates/CQC/CheckedSelection.lean). The [earlier map](hosted-regions.svg) shows the first [327 rows](Hosted.md). |
| [26 closed rectangles](Filled.md) | The sign, equality cases, product and relative bounds hold on the [shaded region](filled-regions.svg). This includes the [first seven](SevenRegions.md), the [band](Band.md) and the [21-row proof](Combined.md). |
| [Three orthogonal pairs](Trine.md) | A separate bound in terms of three complex matrix elements allows any two qubit projective bases. |

Here $x\le z$ are the absolute means of the two qubit scores, each with outcomes $+1$ and $-1$.

**What remains in Lean.** The [explicit theorem in bits](certificates/CQC/GlobalRelease.lean) takes one finite hypothesis in addition to the state and basis assumptions. Its name is `Concrete.passed = true`. The [table proof](Table.md) explains how the two numerical tests on every entry imply the estimates throughout the cover. The [matrix replay](MatrixArchive.md) and the [disk replay](DiskArchive.md) passed on all 1,753 entries using independent integer programs. The [residual equivalence](certificates/CQC/CheckedSelection.lean) reduces the test to 1,154 addresses. The [26-row statement in measurement probabilities](certificates/CQC/FilledRegion.lean) has no finite hypothesis on the specified regions.

[Read the statements and reproduce the applications](PhysicalReplay.md) · [Local dependencies](certificates/three-axioms.txt) · [Global dependencies](certificates/physical-table-axioms.txt)

## How the checks fit together

[TileTarget](CQC/TileTarget.lean) and [Tiles](Tiles.md) identify the remaining obligations. [RectProved](certificates/CQC/RectProved.lean) supplies the [77 fixed comparisons](RectCatalog.md). The [joint application](certificates/CQC/AllFixed.lean) requires the [scalar tests throughout the tiles](CQC/AssembleCertificate.lean). The [comparison guide](Comparisons.md) explains the reduction using the [information estimates](Information.md) and [signed trials](Trials.md). The [matrix verification rules](Rectangles.md), [vertical support](Disk.md), [contact tests](Contact.md) and [dyadic arithmetic](Grid.md) include general implications and an exact check of two signed moment matrices at the first B01 vertex. Their hypotheses must be verified for every use.

The [closed-square transfer](ClosedSmall.md) keeps the constant in a regional bound, including at a rank-deficient limit. The [ten proofs](SquareProof.md) supply its interior bound at $z\le 1/5$. The [recorded trial reduction](Records.md) gives the exact trial formulas for all three types of rectangle and proves how a sound test on each subdivision leaf would suffice. Its independent reader matches 669,480 input coefficients. Lean checks the [concrete itinerary](RecordedProof.md) and the weight restrictions for all 1,753 records. The [concrete moment checks](RectangleChecks.md) verify all 33,504 signed matrices, using [corner interpolation](Corner.md) and [degree-five control polynomials](Fifth.md). The [auxiliary cost tests](Costs.md) also pass on every entry. Lean verifies the deletion and pivot conditions for the [compressed matrices](MatrixReduction.md) on every entry. The [disk checker](DiskChecks.md) proves support from finite certificates, including both orders on `U01_0001` and [`U01_0011`](DiskArchive.md) and two horizontal bands of the first B01 record. The two positive semidefinite matrix tests and disk support still need uniform verification across the cover.

For [one rectangle](ClosedEntry.md), a positive definite approximation preserves the two signed qubit means exactly. The estimate at the original means therefore extends to singular states, including on the lower edges. The theorem assumes the fixed comparisons and verification of that entry alone.

The [uniform matrix checker](MatrixChecks.md) proves that successful finite tests on a subdivision imply both matrix inequalities throughout a rectangle. The numerical tests remain hypotheses until the associated proof terms have been checked.

Lean verifies both matrix inequalities and both disk directions on [two adjoining U01 rectangles](VerifiedU01.md). The [all-rank application](certificates/CQC/RegionalRelease.lean) supplies the fixed comparisons and also covers the closed edge at zero by [a limit inside the rectangle](CQC/ClosedAxis.lean). The independent examples include entangled states of ranks four and six.

The [combined replay](Archive.md) verifies that the 5,421 visits require exactly the predicates indexed by 1,753 records. It gives the all-rank inequality from a passing plan for those records and the fixed comparisons. Here the plan and its acceptance are inputs. The [source](certificates/CQC/IndexedCheck.lean) states the implication with the two explicit squared overlaps.

The original four-field interface below remains available. Its supporting-plane, small-square and cap fields now have proofs. The [joint replay](Regions.md) checks the regenerated certificates and their all-rank applications. The ordinary Lake build below checks the transfers with the finite comparisons as arguments.

## Reproduce the build

From this directory, use the pinned Lean 4.19.0 toolchain, Lake manifest and Mathlib dependencies. Build the original reduction and the later entry modules.

```sh
lake build CQC.CoverGram CQC.CoverDisk CQC.CoverWeights CQC.CoverReconstruction
lake build CQC.ThreeEstimates CQC.TrialCap
lake build CQC.ComparisonInputs CQC.BoxUnrestricted CQC.BoxBounded CQC.BoxTail CQC.ScaleSum
lake build CQC.GramLift CQC.WeylRecords CQC.GramPlan
lake build CQC.TileTarget CQC.WeylCatalogProof CQC.WeylLarge CQC.WeylBandProof
lake build CQC.VerticalMoved CQC.VerticalCurvature CQC.JetInverse CQC.TileMomentSample
lake build CQC.CapClassification CQC.ClosedSmall
for entry in Axis Sector Testing Trial Small Edge Weyl Gram Ledger Check Comparison Box SquareTrace Rectangles Disk Contact Tile Grid GridMoment CapBoundary ClosedSmall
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
