import CQC.SmallSlopeBox
import Mathlib.Tactic.LinearCombination

/-! Control the mixed moment in the small square without dividing
by either qubit mean. All signs of the means are allowed. -/
noncomputable section
namespace CQC.Cover.Rigidity
open CQC.Testing CQC.Testing.Trial Finset
set_option maxHeartbeats 1600000

theorem square_le {x : ℝ} (hx : |x| ≤ 1/5) : x^2 ≤ 1/25 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rwa [sq_abs,show (1/5:ℝ)^2 = 1/25 by norm_num] at h

theorem moment_factor {x z u : ℝ}
    (hx : |x| ≤ 1/5) (hz : |z| ≤ 1/5) (hu : |u| ≤ 1) :
    0 ≤ MomentLift.gamma x z ∧
    |x*d z + MomentLift.gamma x z*(u+x)| ≤ |x|/2 := by
  obtain ⟨ha,hb⟩ := Small.priced_slope (square_le hz)
  obtain ⟨hc,hd⟩ := MomentLift.range_average (square_le hx) (square_le hz)
  have hg : 0 ≤ MomentLift.gamma x z := by
    unfold MomentLift.gamma
    exact mul_nonneg (sq_nonneg _) (by linarith only [hc])
  have he : MomentLift.gamma x z ≤ |x|/20 := by
    have he := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
    rw [← sq, sq_abs] at he
    unfold MomentLift.gamma
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg x),he,abs_nonneg x]
  refine ⟨hg,(abs_add_le _ _).trans ?_⟩
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith only [ha] : 0 ≤ d z),abs_of_nonneg hg]
  have hu' : |u+x| ≤ 6/5 := (abs_add_le _ _).trans (by linarith only [hu,hx])
  linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg x),
    mul_le_mul_of_nonneg_left hu' hg,he,abs_nonneg x]

theorem one_column {x z u v : ℝ} (hx : |x| ≤ 1/5)
    (hz : |z| ≤ 1/5) (hu : |u| ≤ 1) :
    2*z^2*(x*d z+2*x*MomentLift.gamma x z)*(u-x) ≤
      2*x*z*d z*((u-x)*v) + 2*MomentLift.gamma x z*z*((u^2-x^2)*v)
        + (z^2*(u-x)^2+x^2*(v-z)^2)/2 := by
  let c := x*d z+MomentLift.gamma x z*(u+x)
  obtain ⟨hg, hc⟩ := moment_factor hx hz hu
  have hc2 : c^2 ≤ x^2/4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs,div_pow,sq_abs] at h
    exact h.trans_eq (by norm_num)
  have hi := mul_le_mul_of_nonneg_right hc2 (sq_nonneg (v-z))
  have hj := sq_nonneg (z*(u-x)+2*c*(v-z))
  have hk := mul_nonneg hg (mul_nonneg (sq_nonneg z) (sq_nonneg (u-x)))
  unfold c at hi hj
  linarith only [hi,hj,hk]

variable {ι : Type*} [Fintype ι]

theorem weighted {x z : ℝ} (hx : |x| ≤ 1/5) (hz : |z| ≤ 1/5)
    (p u v : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, |u i| ≤ 1)
    (hs : ∑ i, p i * (u i-x) = 0) :
    0 ≤ 2*x*z*d z*(∑ i, p i*((u i-x)*v i)) +
      2*MomentLift.gamma x z*z*(∑ i, p i*((u i^2-x^2)*v i)) +
      (z^2*(∑ i, p i*(u i-x)^2)+x^2*(∑ i, p i*(v i-z)^2))/2 := by
  have h : (2*z^2*(x*d z+2*x*MomentLift.gamma x z)) * (∑ i, p i * (u i-x)) = 0 := by rw [hs, mul_zero]
  rw [← h]
  simp only [mul_sum, ← sum_add_distrib, Finset.sum_div]
  exact sum_le_sum fun i _ => by
    have he := mul_le_mul_of_nonneg_left (one_column (v := v i) hx hz (hu i)) (hp i)
    linarith only [he]

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.square_le
#print axioms CQC.Cover.Rigidity.moment_factor
#print axioms CQC.Cover.Rigidity.one_column
#print axioms CQC.Cover.Rigidity.weighted
