import CQC.ClosedCap

/-! A regional estimate on the positive definite cap suffices
for sign and equality on the closed cap at any rank. The axis
uses the independent record classification. -/
noncomputable section
namespace CQC.Cover.Application.Cap
open CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy
open scoped Matrix ComplexOrder

variable {c k : ℝ} {Q R : Setting} {M : Mat AB}

theorem inequality (h : InteriorBound c k) (hk : 0 ≤ k) (hp : paired Q R) (hs : State M)
    (hz : c ≤ largeMean Q R M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
    vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  rcases (mean_order Q R M).1.eq_or_lt with h₀|hx
  · exact fair_information hp.1 hs h₀.symm
  have he := (mul_nonneg hk (reserve_nonnegative Q R hs)).trans (quantitative h hp hs hx hz)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (Real.log_pos (by norm_num : (1:ℝ)<2)))

theorem product_iff (h : InteriorBound c k) (hk : 1/100000000000000 ≤ k)
    (hp : paired Q R) (hs : State M) (hx : 0 < smallMean Q R M) (hz : c ≤ largeMean Q R M) :
    defect Q R M = 0 ↔ M = productOfMarginals M := by
  refine ⟨fun he => ?_,fun ht => product_zero hs ht Q R⟩
  have hq := relative_bound Q R hs
    ((mul_le_mul_of_nonneg_right hk (reserve_nonnegative Q R hs)).trans
      (quantitative h hp hs hx hz))
  have ht : 0 < 1-largeMean Q R M^2 := by
    linarith only [sq_pos_of_pos hx,Bloch.mean_bound hp.1 hs]
  have hr : 0 < rate Q R M := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hx)) ht
  rw [he] at hq
  exact (subadditivity hs).2.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hq (div_pos hr (by positivity))) (subadditivity hs).1)

theorem classification (h : InteriorBound c k) (hk : 1/100000000000000 ≤ k)
    (hp : paired Q R) (hs : State M) (hz : c ≤ largeMean Q R M) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M := by
  rcases (mean_order Q R M).1.eq_or_lt with he|hx
  · exact fair_classification hp hs he.symm
  exact ⟨fun e => Or.inl ((product_iff h hk hp hs hx hz).mp e),sufficient_equality hs hp⟩

end CQC.Cover.Application.Cap
