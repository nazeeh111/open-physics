import CQC.RowRegion
import CQC.IntervalConclusion

/-! The chosen records suffice for every state with the indicated means.
The finiteness condition on the other rows occurs only in the equivalence
for the whole table. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder

theorem remaining :
    passed = true ↔
      ∀ i : Address, i ≠ 1272 → i ≠ 1273 → i ≠ 1282 → row i = true :=
  outside_three Checked.verified_interval

theorem classified {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : Region (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  obtain ⟨i,ok,hc⟩ := select_row Checked.verified_interval h
  exact classified_at_row i ok hp hs hc

end CQC.Cover.Boxes.Recorded.Concrete

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem three_rectangles
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (region : Concrete.Region (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
      (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Concrete.classified (paired_frames ha hb) ⟨hm,ht⟩ region).2.1

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.remaining
#print axioms CQC.Cover.Boxes.Recorded.Concrete.classified
#print axioms CQC.Cover.Support.three_rectangles
