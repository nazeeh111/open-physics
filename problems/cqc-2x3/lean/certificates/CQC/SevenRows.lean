import CQC.SixRows
import CQC.TwinT02_0008
import CQC.ClosedSampleT

/-! Add a row from the tail of the disk. Its matrix schedules and
its one required disk direction use the same archived address. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem checked1023 : row 1023 = true :=
  of_both 1023 TwinT02_0008.success

theorem outside_seven :
    passed = true ↔
      ∀ i : Address, i ≠ 72 → i ≠ 1023 → i ≠ 1272 → i ≠ 1273 → i ≠ 1282 →
        i ≠ 1297 → i ≠ 1298 → row i = true := by
  rw [outside_six]
  refine ⟨fun h i a _ => h i a, fun h i a b c d e f => ?_⟩
  by_cases t : i = 1023
  · subst i
    exact checked1023
  exact h i a t b c d e f

def seven (x z : ℝ) : Prop :=
  six x z ∨ (x ≤ 3642342/100000000 ∧
    z ∈ Set.Icc (92810368/100000000) (93184229/100000000))

theorem on_seven {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : seven (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  rcases h with hold | ⟨hx,hz⟩
  · exact on_six hp hs hold
  have hc := SampleT02_0008.coordinates ⟨(mean_order Q R M).1, hx⟩ hz
  exact classified_at_row 1023 checked1023 hp hs hc

end CQC.Cover.Boxes.Recorded.Concrete

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem seven_rectangles
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (region : Concrete.seven (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
      (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Concrete.on_seven (paired_frames ha hb) ⟨hm,ht⟩ region).2.1

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.checked1023
#print axioms CQC.Cover.Boxes.Recorded.Concrete.outside_seven
#print axioms CQC.Cover.Boxes.Recorded.Concrete.on_seven
#print axioms CQC.Cover.Support.seven_rectangles
