import CQC.RigidResult
import CQC.RigidCenter

/-! Remove the central hypothesis of the previous product theorem.
Only the unrestricted statement uses the unfinished finite table.
The small-square theorem has no finite hypothesis. -/
noncomputable section
namespace CQC.Cover.Rigidity
open CQC.Cover.Physical CQC.Cover.Physical.Bloch.Near CQC.Cover.Application
open CQC.Cover.Boundary CQC.Entropy CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1800000

theorem central_estimate : CentralEstimate := by
  intro Q R N hp hi hz
  have h : largeMean Q R N ≤ 1/5 := by linarith only [hz]
  obtain ⟨hx,hy⟩ := max_le_iff.mp h
  have a := Columns.interior hp hi h
  have b := (total_bounds hp.1 hi hx hy).1
  unfold total at a b
  linarith only [a,b]

variable {Q R : Setting} {M : Mat AB}

theorem square_complete (hp : paired Q R) (s : State M) (hm : largeMean Q R M ≤ 1/5) :
    1/10000000000 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      defect Q R M :=
  Columns.square_from_rate hp s hm (small_quantitative hp s hm)

theorem product_from_table (h : Concrete.passed = true) (hp : paired Q R) (s : State M) :
    1/5000000000000000 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      defect Q R M :=
  product_from_two_inputs h central_estimate hp s

end CQC.Cover.Rigidity

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boundary CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem square_product
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (h : largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ≤ 1/5) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Rigidity.square_complete (paired_frames ha hb) ⟨hm,ht⟩ h)

theorem product_from_table (h : Concrete.passed = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/5000000000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Rigidity.product_from_table h (paired_frames ha hb) ⟨hm,ht⟩)

end CQC.Cover.Support
#print axioms CQC.Cover.Rigidity.central_estimate
#print axioms CQC.Cover.Rigidity.square_complete
#print axioms CQC.Cover.Rigidity.product_from_table
#print axioms CQC.Cover.Support.square_product
#print axioms CQC.Cover.Support.product_from_table
