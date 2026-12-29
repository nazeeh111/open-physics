import CQC.RigidWeights

/-! The remaining implication for the product bound. All passages
to the boundary use the actual entropy and variance on the closed
cone of states. The hypothesis about the central square concerns
positive definite states only. -/
noncomputable section
namespace CQC.Cover.Rigidity
open CQC.Entropy CQC.Cover.Physical CQC.Cover.Boundary
open CQC.Cover.Application CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2400000

def CentralEstimate : Prop :=
  ∀ (Q R : Setting) (N : Mat AB), paired Q R → Interior N →
    largeMean Q R N ≤ 1/1000000 →
    variance (bornTable Q N)*variance (bornTable R N) ≤
      4000^2 * (Real.log 2 * defect Q R N + reserve Q R N)

variable {Q R : Setting} {M : Mat AB}

theorem central_limit (c : CentralEstimate) (hp : paired Q R) (hs : State M)
    (h : largeMean Q R M ≤ 1/1000000) :
    variance (bornTable Q M)*variance (bornTable R M) ≤
      4000^2 * (Real.log 2 * defect Q R M + reserve Q R M) := by
  refine le_of_tendsto_of_tendsto' ((path_variance Q hs).mul (path_variance R hs))
    ((((path_defect Q R hs).const_mul (Real.log 2)).add
      (path_reserve Q R hs)).const_mul (4000^2)) ?_
  intro n
  exact c Q R _ hp (path_full hs n) ((Upper.path_le Q R M n).trans h)

theorem central_information (hs : State M) (hx : |mean (bornTable Q M)| ≤ 1/5) :
    Real.log 2 * mutualBits (bornTable Q M) ≤ 25/24 * variance (bornTable Q M) := by
  have e := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at e
  have h := Relative.weighted_table (born_nonnegative Q hs.1)
    (by rw [born_total,hs.2,Complex.one_re]) (by linarith only [e])
    (by norm_num : (0:ℝ) ≤ 1) (c := 25/24) (by linarith only [e])
  rw [one_mul] at h
  rw [mutualBits,mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  exact h

/-- State-specific form. The input is an inequality of observed
variances. It includes all states with one independent table. -/
theorem bits_from_variances (hp : paired Q R) (hs : State M)
    (h : largeMean Q R M ≤ 1/5)
    (hv : variance (bornTable Q M)*variance (bornTable R M) ≤
      4000^2 * (Real.log 2 * defect Q R M + reserve Q R M)) :
    1/200000000000 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      defect Q R M := by
  obtain ⟨hx,hz⟩ := max_le_iff.mp h
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hb : 1/2 ≤ Real.log 2 := by
    have e := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at e
    linarith only [e]
  have t := small_quantitative hp hs h
  have g := reserve_nonnegative Q R hs
  have vQ : 0 ≤ variance (bornTable Q M) :=
    variance_nonnegative (born_nonnegative Q hs.1) (by rw [born_total,hs.2,Complex.one_re])
  have h1 := mul_le_mul_of_nonneg_right (central_information hs hx)
    (mul_nonneg h2.le (measured_bits R hs).1)
  have h3 := mul_le_mul_of_nonneg_left (central_information hs hz) vQ
  have hb' : Real.log 2 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      100000000000 * defect Q R M := by
    apply le_of_mul_le_mul_left _ h2
    linarith only [t,g,hv,h1,h3]
  linarith only [hb',mul_le_mul_of_nonneg_right hb
    (mul_nonneg (measured_bits Q hs).1 (measured_bits R hs).1)]

/-- Unconditional, including at the origin. The extra test uses
only the two observed probability tables. -/
theorem from_tables (hp : paired Q R) (hs : State M)
    (h : largeMean Q R M ≤ 1/5)
    (hv : variance (bornTable Q M)*variance (bornTable R M) ≤
      4000^2 * reserve Q R M) :
    1/200000000000 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      defect Q R M := by
  apply bits_from_variances hp hs h
  linarith only [hv,small_quantitative hp hs h,reserve_nonnegative Q R hs]

theorem product_from_two_inputs (h : Concrete.passed = true) (c : CentralEstimate)
    (hp : paired Q R) (hs : State M) :
    1/5000000000000000 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rcases le_total (largeMean Q R M) (1/1000000) with hz|hz
  · have t := bits_from_variances hp hs (by linarith only [hz]) (central_limit c hp hs hz)
    linarith only [t,mul_nonneg (measured_bits Q hs).1 (measured_bits R hs).1]
  exact outside_center h hp hs hz

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.central_limit
#print axioms CQC.Cover.Rigidity.central_information
#print axioms CQC.Cover.Rigidity.bits_from_variances
#print axioms CQC.Cover.Rigidity.from_tables
#print axioms CQC.Cover.Rigidity.product_from_two_inputs
