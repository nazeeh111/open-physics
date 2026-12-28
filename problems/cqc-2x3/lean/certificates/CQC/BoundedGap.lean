import CQC.UniformInformation
import CQC.ClosedSampleB
import CQC.ExplicitBits

/-! A positive fraction of the total mutual information is lost on this
closed rectangle. Equality implies a product even for a singular input. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.SampleB01_0073
open CQC.Cover.Application CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2000000

def region (x z : ℝ) : Prop :=
  x ∈ Set.Icc (26218159/100000000) (26615565/100000000) ∧
  z ∈ Set.Icc (27666666/100000000) (28333333/100000000)

theorem separated {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : region (smallMean Q R M) (largeMean Q R M)) :
    (1/6400000000) * quantum M ≤ defect Q R M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M) := by
  have h₀ := CQC.Cover.Relative.uniform hs (by norm_num : (0:ℝ) ≤ 1/400000000)
    (by norm_num : (0:ℝ) ≤ 26218159/100000000)
    (by norm_num : (28333333:ℝ)/100000000 ≤ 1)
    h.1.1 h.2.2 (information hp hs h.1 h.2).1
  have h₁ : (1/6400000000) * quantum M ≤ defect Q R M :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num) (subadditivity hs).1) h₀
  exact ⟨h₁, product_of_rate hs (by norm_num : (0:ℝ) < 1/6400000000) h₁⟩

end CQC.Cover.Boxes.Recorded.SampleB01_0073

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem bounded_rectangle
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (h : SampleB01_0073.region (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
      (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (SampleB01_0073.information (paired_frames ha hb) ⟨hm,ht⟩ h.1 h.2).2.1

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.SampleB01_0073.separated
#print axioms CQC.Cover.Support.bounded_rectangle
