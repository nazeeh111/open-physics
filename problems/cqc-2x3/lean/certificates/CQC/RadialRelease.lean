import CQC.CheckedSelection
import CQC.RadialPhysical
import CQC.RadialArea
import CQC.ClosedRows1272To1753

/-!
Join the two numerical decisions at each selected address, the
geometric check of the complement and the all-rank entropy estimate.
The statement at the end has no finite verification hypothesis.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Selected
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

theorem coincide : ids = CheckedSelection.ids := rfl

theorem actual : ∀ i ∈ ids, row i = true := CheckedSelection.checked

theorem outstanding : (ids.toFinsetᶜ : Finset Address).card = 1154 := by
  rw [coincide, Finset.card_compl, Fintype.card_fin,
    List.toFinset_card_of_nodup CheckedSelection.distinct, CheckedSelection.size]

theorem permitted : (141:ℝ)/250 ≤ 1/2 + ((1282564733503296 : ℕ) : ℝ)/20000000000000000 := by norm_num

variable {Q R : Setting} {M : Mat AB}

theorem classified (hp : paired Q R) (hs : State M)
    (h : Radial.region ids (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  Radial.classification actual hp hs h

theorem weighted (hp : paired Q R) (hs : State M)
    (h : Radial.region ids (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * CQC.Cover.Rigidity.weightedBits Q R M ≤ defect Q R M :=
  CQC.Cover.Rigidity.weighted_gap hs (by norm_num) (classified hp hs h).1

theorem loss (hp : paired Q R) (hs : State M)
    (h : Radial.region ids (smallMean Q R M) (largeMean Q R M)) :
    let t := 1/400000000 * smallMean Q R M ^ 2 * (1 - largeMean Q R M ^ 2)
    t / (1+t) * quantum M ≤ defect Q R M := by
  have hz : largeMean Q R M ≤ 1 := by
    nlinarith only [Bloch.mean_bound hp.1 hs, sq_nonneg (smallMean Q R M)]
  exact CQC.Cover.Relative.uniform hs (by norm_num) (mean_order Q R M).1 hz
    le_rfl le_rfl (classified hp hs h).1

theorem regional_gap (hp : paired Q R) (hs : State M)
    (h : Radial.region ids (smallMean Q R M) (largeMean Q R M)) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M :=
  Radial.product actual hp hs h

theorem for_all_bases (hp : paired Q R) (hs : State M)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 141/250) :
    Radial.region ids (smallMean Q R M) (largeMean Q R M) :=
  Radial.purity disk (by decide +kernel) hp hs (hq.trans permitted)

theorem all_U : Segment 1272 1753 := rows1272to1753

theorem in_band (p : ℕ × ℕ) (h : p ∈ Radial.bands)
    (hx : smallMean Q R M ≤ Geometry.coord p.1)
    (hz : largeMean Q R M ≤ Geometry.coord p.2) :
    Radial.region ids (smallMean Q R M) (largeMean Q R M) :=
  Radial.band strips h (mean_order Q R M).1 (mean_order Q R M).2 hx hz

theorem product_in_band (hp : paired Q R) (hs : State M)
    (p : ℕ × ℕ) (h : p ∈ Radial.bands)
    (hx : smallMean Q R M ≤ Geometry.coord p.1)
    (hz : largeMean Q R M ≤ Geometry.coord p.2) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M :=
  Radial.product actual hp hs (in_band p h hx hz)

end CQC.Cover.Boxes.Recorded.Concrete.Selected

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

theorem checked_product
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 141/250) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  radial_product (QA := QA) (RA := RA) (QB := QB) (RB := RB)
    Concrete.Selected.actual Concrete.Selected.disk (by decide +kernel)
    ha hb hm ht (hq.trans Concrete.Selected.permitted)

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.coincide
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.actual
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.outstanding
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.permitted
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.classified
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.weighted
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.loss
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.regional_gap
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.for_all_bases
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.all_U
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.in_band
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Selected.product_in_band
#print axioms CQC.Cover.Support.checked_product
