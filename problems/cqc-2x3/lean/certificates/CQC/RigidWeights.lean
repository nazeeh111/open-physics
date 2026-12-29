import CQC.RigidRegions

/-! Convert the variance estimate into a product estimate without
sorting the settings or assuming that the binary laws have full
support. The weights vanish continuously on the pure-state poles. -/
noncomputable section
namespace CQC.Cover.Rigidity
open CQC.Entropy CQC.Cover.Physical CQC.Cover.Boundary
open CQC.Cover.Application CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2200000

def weight (x z : ℝ) := (1-x^2)*z^2 + (1-z^2)*x^2

theorem measured_weight (Q : Setting) {M : Mat AB} (hs : State M) :
    (1-mean (bornTable Q M)^2) * mutualBits (bornTable Q M) * Real.log 2 ≤
      variance (bornTable Q M) := by
  have h := born_nonnegative Q hs.1
  have e : ∑ i, ∑ j, bornTable Q M i j = 1 := by rw [born_total,hs.2,Complex.one_re]
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rcases lt_or_ge (mean (bornTable Q M)^2) 1 with hh|hh
  · rw [mul_assoc,mutualBits,div_mul_cancel₀ _ h2.ne']
    exact Relative.measured_variance h e hh
  have hi := (measured_bits Q hs).1
  exact (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hi) h2.le).trans
    (variance_nonnegative h e)

variable {Q R : Setting} {M : Mat AB}

theorem weighted_pair (Q R : Setting) (hs : State M) :
    weight (mean (bornTable Q M)) (mean (bornTable R M)) *
      (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) * Real.log 2 ≤
      reserve Q R M := by
  have h (U V : Setting) :=
    mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (measured_weight U hs) (measured_bits V hs).1).trans
        (mul_le_of_le_one_right
          (variance_nonnegative (born_nonnegative U hs.1) (by rw [born_total,hs.2,Complex.one_re]))
          (measured_bits V hs).2)) (sq_nonneg (mean (bornTable V M)))
  unfold weight reserve
  linarith only [h Q R,h R Q]

theorem product_rate (hs : State M) {k : ℝ} (hk : 0 ≤ k)
    (hv : k * reserve Q R M ≤ Real.log 2 * defect Q R M) :
    k * weight (mean (bornTable Q M)) (mean (bornTable R M)) *
      (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤ defect Q R M := by
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<2))
  linarith only [hv,mul_le_mul_of_nonneg_left (weighted_pair Q R hs) hk]

theorem weight_disk {x z : ℝ} (h : x^2+z^2 ≤ 1) :
    (x^2+z^2)/2 ≤ weight x z := by
  unfold weight
  have e := mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg x) (sq_nonneg z))
  linarith only [e,sq_nonneg (x^2-z^2)]

theorem weight_square {x z : ℝ} (h : max |x| |z| ≤ 1/5) :
    24/25 * (x^2+z^2) ≤ weight x z := by
  obtain ⟨a,b⟩ := max_le_iff.mp h
  have u := pow_le_pow_left₀ (abs_nonneg _) a 2
  have v := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at u v
  unfold weight
  linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg z),
    mul_le_mul_of_nonneg_right v (sq_nonneg x)]

/-- Unconditional on the entire closed square, including zero columns. -/
theorem square_rate (hp : paired Q R) (hs : State M) (hz : largeMean Q R M ≤ 1/5) :
    (3/12500)*(mean (bornTable Q M)^2+mean (bornTable R M)^2) *
      (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤ defect Q R M := by
  have h := product_rate hs (by norm_num) (small_quantitative hp hs hz)
  have e := weight_square hz
  have b := mul_nonneg (measured_bits Q hs).1 (measured_bits R hs).1
  linarith only [h,mul_le_mul_of_nonneg_right e b]

theorem square_bits (hp : paired Q R) (hs : State M) (hz : largeMean Q R M ≤ 1/5)
    (ho : 1/1000000 ≤ largeMean Q R M) :
    (1/5000000000000000) * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  have e : 1/5000000000000000 ≤ (3/12500) *
      (mean (bornTable Q M)^2+mean (bornTable R M)^2) := by
    unfold largeMean at ho
    rcases le_max_iff.mp ho with a|a
    · have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/1000000) a 2
      rw [sq_abs] at k
      linarith only [k,sq_nonneg (mean (bornTable R M))]
    have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/1000000) a 2
    rw [sq_abs] at k
    linarith only [k,sq_nonneg (mean (bornTable Q M))]
  exact (mul_le_mul_of_nonneg_right e
    (mul_nonneg (measured_bits Q hs).1 (measured_bits R hs).1)).trans (square_rate hp hs hz)

theorem outside_center (h : Concrete.passed = true) (hp : paired Q R) (hs : State M)
    (ho : 1/1000000 ≤ largeMean Q R M) :
    (1/5000000000000000) * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rcases le_total (largeMean Q R M) (1/5) with hz|hz
  · exact square_bits hp hs hz ho
  exact exterior_from_table h hp hs hz

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.measured_weight
#print axioms CQC.Cover.Rigidity.weighted_pair
#print axioms CQC.Cover.Rigidity.product_rate
#print axioms CQC.Cover.Rigidity.weight_disk
#print axioms CQC.Cover.Rigidity.weight_square
#print axioms CQC.Cover.Rigidity.square_rate
#print axioms CQC.Cover.Rigidity.square_bits
#print axioms CQC.Cover.Rigidity.outside_center
