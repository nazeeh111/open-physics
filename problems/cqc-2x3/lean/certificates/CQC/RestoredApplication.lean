import CQC.SectorResult
import CQC.RestoredRows

/-!
The union bound uses actual row membership. The complement count is
for the original table proof and says nothing about points covered by
other arguments. All local bases and states may be complex.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.RestoredRows
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 131072
set_option maxHeartbeats 60000000

def region (x z : ℝ) : Prop :=
  ∃ i ∈ ids,
    x ∈ Set.Icc (Geometry.coord (Index.entry i).region.left)
      (Geometry.coord (Index.entry i).region.right) ∧
    z ∈ Set.Icc (Geometry.coord (Index.entry i).region.low)
      (Geometry.coord (Index.entry i).region.high)

theorem outstanding : (ids.toFinsetᶜ : Finset Address).card = 1426 := by
  rw [Finset.card_compl, Fintype.card_fin, List.toFinset_card_of_nodup distinct, size]

variable {Q R : Setting} {M : Mat AB}

theorem classified (hp : paired Q R) (hs : State M)
    (h : region (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  obtain ⟨i,hi,hit⟩ := h
  have a := verified i (checked i hi)
  exact ⟨Entry.quantitative_closed CQC.Cover.Application.verified_atoms a hp hs hit,
    Entry.classified CQC.Cover.Application.verified_atoms a hp hs hit⟩

theorem fraction (hp : paired Q R) (hs : State M)
    (h : region (smallMean Q R M) (largeMean Q R M)) :
    let t := 1/400000000 * (smallMean Q R M)^2 * (1-(largeMean Q R M)^2)
    t/(1+t) * quantum M ≤ defect Q R M := by
  have b := Bloch.mean_bound hp.1 hs
  have hle : largeMean Q R M ≤ 1 := by
    nlinarith only [b,sq_nonneg (smallMean Q R M),sq_nonneg (largeMean Q R M - 1)]
  exact CQC.Cover.Relative.uniform hs (by norm_num : (0:ℝ) ≤ 1/400000000)
    (mean_order Q R M).1 hle le_rfl le_rfl (classified hp hs h).1

end CQC.Cover.Boxes.Recorded.Concrete.RestoredRows

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem restored_region
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hr : Concrete.RestoredRows.region (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
      (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Concrete.RestoredRows.classified (paired_frames ha hb) ⟨hm,ht⟩ hr).2.1

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.RestoredRows.outstanding
#print axioms CQC.Cover.Boxes.Recorded.Concrete.RestoredRows.classified
#print axioms CQC.Cover.Boxes.Recorded.Concrete.RestoredRows.fraction
#print axioms CQC.Cover.Support.restored_region
