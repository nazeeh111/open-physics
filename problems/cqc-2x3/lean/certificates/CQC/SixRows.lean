import CQC.FourRows
import CQC.TwinU01_0026
import CQC.TwinU01_0027
import CQC.AdjacentGap

/-! Two more addresses form a full strip with both means bounded away
from zero. Its upper half joins the earlier rectangle on x = 1/25. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem checked1297 : row 1297 = true :=
  of_both 1297 TwinU01_0026.success

theorem checked1298 : row 1298 = true :=
  of_both 1298 TwinU01_0027.success

theorem outside_six :
    passed = true ↔
      ∀ i : Address, i ≠ 72 → i ≠ 1272 → i ≠ 1273 → i ≠ 1282 →
        i ≠ 1297 → i ≠ 1298 → row i = true := by
  rw [outside_four]
  refine ⟨fun h i a b c d _ _ => h i a b c d, fun h i a b c d => ?_⟩
  by_cases e : i = 1297
  · subst i
    exact checked1297
  by_cases f : i = 1298
  · subst i
    exact checked1298
  exact h i a b c d e f

def six (x z : ℝ) : Prop :=
  four x z ∨ (x ∈ Set.Icc (1/25) (2/25) ∧ z ∈ Set.Icc (7/20) (2/5))

theorem on_six {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : six (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  rcases h with hold | ⟨hx,hz⟩
  · exact on_four hp hs hold
  have hx' : smallMean Q R M ∈ Set.Icc (4000000/100000000) (8000000/100000000) := by
    norm_num at hx ⊢
    exact hx
  rcases le_total (largeMean Q R M) (3/8) with h | h
  · have hb : largeMean Q R M ∈ Set.Icc (35000000/100000000) (37500000/100000000) := by
      norm_num
      exact ⟨hz.1,h⟩
    exact classified_at_row 1297 checked1297 hp hs (SampleU01_0026.coordinates hx' hb)
  have hb : largeMean Q R M ∈ Set.Icc (37500000/100000000) (40000000/100000000) := by
    norm_num
    exact ⟨h,hz.2⟩
  exact classified_at_row 1298 checked1298 hp hs (SampleU01_0027.coordinates hx' hb)

end CQC.Cover.Boxes.Recorded.Concrete

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem six_rectangles
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (region : Concrete.six (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
      (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Concrete.on_six (paired_frames ha hb) ⟨hm,ht⟩ region).2.1

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.checked1297
#print axioms CQC.Cover.Boxes.Recorded.Concrete.checked1298
#print axioms CQC.Cover.Boxes.Recorded.Concrete.outside_six
#print axioms CQC.Cover.Boxes.Recorded.Concrete.on_six
#print axioms CQC.Cover.Support.six_rectangles
