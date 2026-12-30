import CQC.RigidProduct

/-! Keep the two weights when one passes from conditional variances to
information. A table with a deterministic first marginal has zero
weight in the corresponding direction. No logarithm of zero or inverse
of a singular matrix is needed for this step. -/
noncomputable section
namespace CQC.Cover.Rigidity
open CQC.Entropy CQC.Cover.Boundary CQC.Cover.Physical
open CQC.Cover.Relative
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3000000

variable {Q R : Setting} {M : Mat AB}

theorem closed_variance (Q : Setting) (hs : State M) :
    (1 - mean (bornTable Q M)^2) * information (bornTable Q M) ≤
      variance (bornTable Q M) := by
  have h := born_nonnegative Q hs.1
  have hn : ∑ i, ∑ j, bornTable Q M i j = 1 := by
    rw [born_total, hs.2, Complex.one_re]
  rcases (total_mean Q hs).eq_or_lt with e|e
  · rw [e,sub_self,zero_mul]
    exact variance_nonnegative h hn
  exact measured_variance h hn e

/-- Each table is multiplied by the square of the other mean and by
the variance of its own binary marginal. -/
def weightedBits (Q R : Setting) (M : Mat AB) : ℝ :=
  mean (bornTable Q M)^2 * (1 - mean (bornTable R M)^2) * mutualBits (bornTable R M) +
  mean (bornTable R M)^2 * (1 - mean (bornTable Q M)^2) * mutualBits (bornTable Q M)

theorem weighted_le (Q R : Setting) (hs : State M) :
    Real.log 2 * weightedBits Q R M ≤ reserve Q R M := by
  have h2 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have cancel (t : ℝ) (p : Table) :
      Real.log 2 * (t * mutualBits p) = t * information p := by
    unfold mutualBits
    field_simp
  rw [weightedBits,mul_add,cancel,cancel,mul_assoc (mean (bornTable Q M)^2),
    mul_assoc (mean (bornTable R M)^2)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (closed_variance R hs) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (closed_variance Q hs) (sq_nonneg _))

theorem weighted_gap (hs : State M) {k : ℝ} (hk : 0 ≤ k)
    (h : k * reserve Q R M ≤ Real.log 2 * defect Q R M) :
    k * weightedBits Q R M ≤ defect Q R M := by
  apply le_of_mul_le_mul_left _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (weighted_le Q R hs) hk).trans h

def crossWeight (x z : ℝ) := x^2 * (1-z^2) + z^2 * (1-x^2)

theorem sorted_weight (u v : ℝ) :
    crossWeight (min |u| |v|) (max |u| |v|) = crossWeight u v := by
  rcases le_total |u| |v| with h|h
  · simp only [min_eq_left h,max_eq_right h,crossWeight,sq_abs]
  simp only [min_eq_right h,max_eq_left h,crossWeight,sq_abs,add_comm]

theorem product_le_weighted (Q R : Setting) (hs : State M) :
    crossWeight (smallMean Q R M) (largeMean Q R M) *
      (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤ weightedBits Q R M := by
  obtain ⟨q,q'⟩ := measured_bits Q hs
  obtain ⟨r,r'⟩ := measured_bits R hs
  rw [smallMean,largeMean,sorted_weight,crossWeight,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left r q')
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (total_mean R hs))))
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right q r')
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (total_mean Q hs))))

theorem product_at (hs : State M) {k c : ℝ} (hk : 0 ≤ k)
    (h : k * reserve Q R M ≤ Real.log 2 * defect Q R M)
    (hc : c ≤ crossWeight (smallMean Q R M) (largeMean Q R M)) :
    k*c * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤ defect Q R M := by
  rw [mul_assoc]
  refine le_trans ?_ (weighted_gap hs hk h)
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hc
      (mul_nonneg (measured_bits Q hs).1 (measured_bits R hs).1)).trans
        (product_le_weighted Q R hs)) hk

/-- At a prescribed squared radius the least weight occurs on the diagonal. -/
theorem radial_weight {x z t : ℝ} (hd : x^2 + z^2 ≤ 1) (ht : t ≤ x^2 + z^2) :
    t * (1 - t/2) ≤ crossWeight x z := by
  have e : 0 ≤ 2 - (x^2 + z^2) - t := by linarith only [hd,ht]
  unfold crossWeight
  linarith only [mul_nonneg (sub_nonneg.mpr ht) e,sq_nonneg (x^2 - z^2)]

theorem outer_weight {x z : ℝ} (hd : x^2+z^2 ≤ 1) (hz : 1/5 ≤ z) :
    1/25 ≤ crossWeight x z := by
  rcases le_total (z^2) (1/2) with h|h
  · unfold crossWeight
    have ez : (1/5:ℝ)^2 ≤ z^2 := pow_le_pow_left₀ (by norm_num) hz 2
    linarith only [ez,mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*z^2 by linarith only [h])]
  exact le_trans (by norm_num : (1:ℝ)/25 ≤ 1/2 * (1 - (1/2)/2))
    (radial_weight hd (by linarith only [h,sq_nonneg x]))

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.closed_variance
#print axioms CQC.Cover.Rigidity.weighted_le
#print axioms CQC.Cover.Rigidity.weighted_gap
#print axioms CQC.Cover.Rigidity.sorted_weight
#print axioms CQC.Cover.Rigidity.product_le_weighted
#print axioms CQC.Cover.Rigidity.product_at
#print axioms CQC.Cover.Rigidity.radial_weight
#print axioms CQC.Cover.Rigidity.outer_weight
