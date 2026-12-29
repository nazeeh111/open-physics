import CQC.RigidEnergy
import CQC.CoverProduct

/-! Relate the two costs in the small square and the observed
mutual information outside it to the same variance expression. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Cover.Boundary CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1800000

theorem rigid_costs {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    labelCost R M + rest Q R M ≤ 3*(Real.log 2 * defect Q R M + reserve Q R M) ∧
    labelCost Q M + rest R Q M ≤ 3*(Real.log 2 * defect Q R M + reserve Q R M) := by
  have h := rigid_budget hp hi hx hz
  have k := rigid_budget (unbiased_reverse hp) hi hz hx
  have hv := reserve_nonnegative Q R (M := M) ⟨hi.1.posSemidef,hi.2.1⟩
  have r : reserve R Q M = reserve Q R M := by rw [reserve,reserve,add_comm]
  have g : defect R Q M = defect Q R M := by rw [defect,defect,add_comm]
  rw [r,g] at k
  constructor
  · linarith only [h, hv, rigid_label R hi, rigid_residual hp hi]
  · linarith only [k, hv, rigid_label Q hi, rigid_residual (unbiased_reverse hp) hi]

theorem variance_upper (Q : Setting) {M : Mat AB} (hs : State M) :
    variance (bornTable Q M) ≤ 1 - mean (bornTable Q M)^2 := by
  have hb := born_nonnegative Q hs.1
  have hm : ∑ i, ∑ j, bornTable Q M i j = 1 := by rw [born_total,hs.2,Complex.one_re]
  rw [Fin.sum_univ_two] at hm
  unfold variance
  refine sub_le_sub ?_ le_rfl
  exact (sum_le_sum fun j _ => (Boundary.bounds (hb 0 j) (hb 1 j)).2).trans_eq
    ((sum_add_distrib).trans hm)

theorem rigid_outer {Q R : Setting} (hp : paired Q R)
    {M : Mat AB} (hs : State M) (ho : |mean (bornTable Q M)| ≤ |mean (bornTable R M)|)
    (hz : 1/5 ≤ |mean (bornTable R M)|) :
    information (bornTable Q M) ≤ 50 * reserve Q R M ∧
    variance (bornTable Q M) * variance (bornTable R M) ≤ 25 * reserve Q R M := by
  have he := closed_disk hs hp
  rw [smallMean,largeMean,min_eq_left ho,max_eq_right ho,sq_abs,sq_abs] at he
  have ho' := pow_le_pow_left₀ (abs_nonneg _) ho 2
  rw [sq_abs,sq_abs] at ho'
  have hz' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/5) hz 2
  rw [sq_abs] at hz'
  have hv (S : Setting) : 0 ≤ variance (bornTable S M) :=
    variance_nonnegative (born_nonnegative S hs.1) (by rw [born_total, hs.2, Complex.one_re])
  have hq : mean (bornTable Q M)^2 < 1 := by linarith only [he,ho']
  have hb := Relative.weighted_table (born_nonnegative Q hs.1)
    (by rw [born_total,hs.2,Complex.one_re]) hq (by norm_num : (0:ℝ) ≤ 1)
    (by linarith only [he,ho'] : 1 ≤ 2 * (1-mean (bornTable Q M)^2))
  have h1 := mul_le_mul_of_nonneg_right hz' (hv Q)
  have h2 := mul_nonneg (sq_nonneg (mean (bornTable Q M))) (hv R)
  have h3 := mul_le_mul_of_nonneg_left (variance_upper R hs) (hv Q)
  unfold reserve
  constructor
  · linarith only [h1,h2,hb]
  · linarith only [h1,h2,h3,mul_nonneg (hv Q) (sq_nonneg (mean (bornTable R M)))]

theorem rigid_outer_bits {Q R : Setting} (hp : paired Q R)
    {M : Mat AB} (hs : State M) (ho : |mean (bornTable Q M)| ≤ |mean (bornTable R M)|)
    (hz : 1/5 ≤ |mean (bornTable R M)|) {k : ℝ} (hk : 0 ≤ k)
    (ha : k * reserve Q R M ≤ Real.log 2 * defect Q R M) :
    k/50 * mutualBits (bornTable Q M) ≤ defect Q R M := by
  rw [mutualBits,← mul_div_assoc,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith only [ha, mul_le_mul_of_nonneg_left (rigid_outer hp hs ho hz).1 hk]

end CQC.Cover.Physical.Bloch
#print axioms CQC.Cover.Physical.Bloch.rigid_costs
#print axioms CQC.Cover.Physical.Bloch.variance_upper
#print axioms CQC.Cover.Physical.Bloch.rigid_outer
#print axioms CQC.Cover.Physical.Bloch.rigid_outer_bits
