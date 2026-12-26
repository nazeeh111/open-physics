import CQC.PlanePricing
import CQC.PlaneSlack
import CQC.PlaneCircle

/-! The supporting-plane region as a theorem about complex matrices.
There is no rank restriction and no condition on the relative positions
of the two qutrit bases. Product states are the only equality cases
in this region. -/
noncomputable section
namespace CQC.Cover.Plane
open CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy
open scoped Matrix ComplexOrder

def Above (x z : ℝ) := ∃ a b, Margin.margin a b ∧ a ≤ x ∧ b ≤ z

theorem supports_above {x z : ℝ} (ha : Above x z) (hd : x^2+z^2 < 1) : Supports x z := by
  obtain ⟨a,b,h,hx,hz⟩ := ha
  exact ⟨grad x z,grad z x,fun _ _ hu => slack h hx hz hd hu⟩

theorem quantitative {Q R : Setting} {M : Mat AB}
    (hp : unbiased Q.first R.first) (hs : State M)
    (ha : Above (smallMean Q R M) (largeMean Q R M)) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M := by
  rcases (Bloch.mean_bound hp hs).eq_or_lt with h|h
  · obtain ⟨e1,e2⟩ := Bloch.pure_circle hp hs h
    rw [e1,mul_zero,e2]
    exact mul_nonneg (Real.log_pos (by norm_num : (1:ℝ)<2)).le (subadditivity hs).1
  exact Bloch.both_orders hp hs (supports_above ha h)

theorem inequality {Q R : Setting} {M : Mat AB}
    (hp : unbiased Q.first R.first) (hs : State M)
    (ha : Above (smallMean Q R M) (largeMean Q R M)) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
    vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  have h := le_trans (mul_nonneg (by norm_num) (reserve_nonnegative Q R hs))
    (quantitative hp hs ha)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)))

theorem equality {Q R : Setting} {M : Mat AB}
    (hp : unbiased Q.first R.first) (hs : State M)
    (ha : Above (smallMean Q R M) (largeMean Q R M)) :
    defect Q R M = 0 ↔ M = productOfMarginals M := by
  refine ⟨fun he => ?_,fun he => product_zero hs he Q R⟩
  have h := relative_bound Q R hs (quantitative hp hs ha)
  obtain ⟨a,b,hm,hx,_⟩ := ha
  have h1 : 0 < smallMean Q R M := (by norm_num : (0:ℝ) < 1/200).trans_le (hm.1.le.trans hx)
  have h2 : 0 < 1 - largeMean Q R M ^ 2 := by
    linarith only [sq_pos_of_pos h1,Bloch.mean_bound hp hs]
  have hr : 0 < rate Q R M := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos h1)) h2
  rw [he] at h
  exact (subadditivity hs).2.mp (le_antisymm
    (nonpos_of_mul_nonpos_right h (div_pos hr (by positivity))) (subadditivity hs).1)

theorem regional : ∀ a b : ℝ, Margin.margin a b → ∀ x z : ℝ, a ≤ x → b ≤ z → x ≤ z →
    x^2+z^2 < 1 → Application.target x z := by
  intro a b h x z hx hz _ _ Q R M hp hs e1 e2
  exact quantitative hp.1 ⟨hs.1.posSemidef,hs.2.1⟩
    ⟨a,b,h,hx.trans_eq e1.symm,hz.trans_eq e2.symm⟩

end CQC.Cover.Plane
