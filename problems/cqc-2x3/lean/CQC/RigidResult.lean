import CQC.RigidLaw
import CQC.RigidBits
import CQC.ExplicitBits

/-! With both means zero the variance product is already paid for
by the information gap. No finite comparison tables are needed.
In the full square a separate lemma accepts the regional reserve. -/
noncomputable section
namespace CQC.Cover.Columns
open CQC.Cover.Physical CQC.Cover.Boundary CQC.Entropy CQC.Cover.Rigidity
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1800000

variable {Q R : Setting} {M : Mat AB}

theorem fair_bits (hp : paired Q R) (s : State M)
    (hx : mean (bornTable Q M) = 0) (hz : mean (bornTable R M) = 0) :
    1/2500000 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤ defect Q R M := by
  have t := fair hp s hx hz
  have h := measured_pair s (Q := Q) (R := R) (by rw [largeMean,hx,hz];norm_num)
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have b := mul_nonneg h2.le (mul_nonneg (measured_bits Q s).1 (measured_bits R s).1)
  apply le_of_mul_le_mul_left _ h2
  linarith only [t,h,mul_le_mul_of_nonneg_right log_lower b,b]

theorem square_from_rate (hp : paired Q R) (s : State M)
    (hm : largeMean Q R M ≤ 1/5)
    (hc : 1/4000*reserve Q R M ≤ Real.log 2*defect Q R M) :
    1/10000000000 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      defect Q R M :=
  convert_pair s hm (closed hp s hm) hc

end CQC.Cover.Columns

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boundary CQC.Entropy
open scoped Matrix ComplexOrder

theorem measured_product {Q R : Setting} {M : Mat AB} (h : M.PosSemidef)
    {c : ℝ} (bound : c * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      defect Q R M) :
    measured (bornTable Q M) + measured (bornTable R M) +
      c * (measured (bornTable Q M)*measured (bornTable R M)) ≤
      spectral (redA_psd h) + spectral (redB_psd h) - spectral h := by
  rw [measured_eq (born_nonnegative Q h),measured_eq (born_nonnegative R h),
      spectral_eq,spectral_eq,spectral_eq]
  rw [defect,quantum] at bound
  linarith only [bound]

theorem fair_product
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hx : mean (bornTable ⟨QA,QB⟩ M) = 0) (hz : mean (bornTable ⟨RA,RB⟩ M) = 0) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/2500000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Columns.fair_bits (paired_frames ha hb) ⟨hm,ht⟩ hx hz)

end CQC.Cover.Support
#print axioms CQC.Cover.Columns.fair_bits
#print axioms CQC.Cover.Columns.square_from_rate
#print axioms CQC.Cover.Support.measured_product
#print axioms CQC.Cover.Support.fair_product
