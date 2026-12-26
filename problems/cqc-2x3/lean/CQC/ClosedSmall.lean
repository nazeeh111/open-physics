import CQC.ThreeEstimates
import CQC.BoxOrdering

/-! A fixed lower bound on the variance reserve gives a relative bound
with the same coefficient. For closed upper bounds on the larger mean,
white noise alone suffices to transfer the interior estimate to all ranks. -/

noncomputable section
namespace CQC.Cover.Relative
open CQC.Entropy CQC.Cover.Boundary CQC.Cover.Physical Finset

def regionalRate (k : ℝ) (Q R : Setting) (M : Mat AB) :=
  k * smallMean Q R M ^ 2 * (1 - largeMean Q R M ^ 2)

theorem regionalRate_eq (k : ℝ) (Q R : Setting) (M : Mat AB) :
    regionalRate k Q R M = (100000000000000*k) * rate Q R M := by
  unfold regionalRate rate
  ring

/-- The rate is zero on the axes. There is no division by a possibly
vanishing outcome probability in this implication. -/
theorem regional_bound (Q R : Setting) {M : Mat AB} (hs : State M) {k : ℝ}
    (hk : 0 ≤ k) (hv : k * reserve Q R M ≤ Real.log 2 * defect Q R M) :
    (regionalRate k Q R M / (1 + regionalRate k Q R M)) * quantum M ≤ defect Q R M := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp := reserve_nonnegative Q R hs
  have hd := nonneg_of_mul_nonneg_right ((mul_nonneg hk hp).trans hv) h2
  have hr := rate_nonneg Q R hs
  have hz : 0 ≤ regionalRate k Q R M := by rw [regionalRate_eq]; positivity
  rcases hr.eq_or_lt with he | he
  · rw [regionalRate_eq,← he,mul_zero,zero_div,zero_mul]
    exact hd
  have total (U : Setting) : ∑ i, ∑ j, bornTable U M i j = 1 := by
    rw [born_total,hs.2,Complex.one_re]
  obtain ⟨ha,hb⟩ := weight_pair Q R M
  have strict (U V : Setting) (h : rate Q R M ≤ (1/100000000000000:ℝ) *
      mean (bornTable V M)^2 * (1 - mean (bornTable U M)^2)) :
      mean (bornTable U M)^2 < 1 := by
    by_contra! hh
    exact (not_le_of_lt (he.trans_le h))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hh))
  have qa := weighted_table (born_nonnegative Q hs.1) (total Q) (strict Q R ha) hr ha
  have rb := weighted_table (born_nonnegative R hs.1) (total R) (strict R Q hb) hr hb
  have base : rate Q R M * (information (bornTable Q M) + information (bornTable R M)) ≤
      (1/100000000000000:ℝ) * reserve Q R M := by
    unfold reserve
    linarith only [qa,rb]
  have mid : regionalRate k Q R M * (information (bornTable Q M) +
      information (bornTable R M)) ≤ Real.log 2 * defect Q R M := by
    rw [regionalRate_eq,mul_assoc]
    refine (mul_le_mul_of_nonneg_left base (by positivity : 0 ≤ (100000000000000:ℝ)*k)).trans ?_
    exact le_trans (le_of_eq (show (100000000000000:ℝ)*k *
      ((1/100000000000000:ℝ)*reserve Q R M) = k*reserve Q R M by ring)) hv
  have sum : regionalRate k Q R M * (mutualBits (bornTable Q M) + mutualBits (bornTable R M))
      ≤ defect Q R M := by
    rw [mutualBits,mutualBits,← add_div,← mul_div_assoc,div_le_iff₀ h2,mul_comm _ (Real.log 2)]
    exact mid
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold defect at sum ⊢
  linarith only [sum]

end CQC.Cover.Relative

namespace CQC.Cover.Application.Upper
open CQC.Cover.Physical CQC.Cover.Boundary CQC.Cover.Relative CQC.Entropy Filter Topology
open scoped Matrix ComplexOrder

variable {c k : ℝ} {Q R : Setting} {M : Mat AB}

def InteriorBound (c k : ℝ) : Prop :=
  ∀ x z, 0 ≤ x → x ≤ z → z ≤ c → Regional k x z

theorem mean_mix (Q : Setting) (M : Mat AB) (t : ℝ) :
    mean (bornTable Q (mix M (1/6) t)) = (1-t) * mean (bornTable Q M) := by
  simp only [mean,born_mix,add_sub_add_right_eq_sub,← mul_sub,← Finset.mul_sum]

theorem path_le (Q R : Setting) (M : Mat AB) (n : ℕ) :
    largeMean Q R (mixPath M n) ≤ largeMean Q R M := by
  have h (S : Setting) : |mean (bornTable S (mixPath M n))| ≤ |mean (bornTable S M)| := by
    have ha : 1/((n:ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    rw [mixPath,mean_mix,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity))
  exact max_le_max (h Q) (h R)

theorem quantitative (h : InteriorBound c k) (hp : paired Q R) (hs : State M)
    (hc : largeMean Q R M ≤ c) :
    k * reserve Q R M ≤ Real.log 2 * defect Q R M := by
  refine le_of_tendsto_of_tendsto' ((path_reserve Q R hs).const_mul k)
    ((path_defect Q R hs).const_mul (Real.log 2)) ?_
  intro n
  have hm := mean_order Q R (mixPath M n)
  exact h _ _ hm.1 hm.2 ((path_le Q R M n).trans hc) Q R _ hp (path_full hs n) rfl rfl

theorem information (h : InteriorBound c k) (hk : 0 ≤ k) (hp : paired Q R) (hs : State M)
    (hc : largeMean Q R M ≤ c) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  have he := (mul_nonneg hk (reserve_nonnegative Q R hs)).trans (quantitative h hp hs hc)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (Real.log_pos (by norm_num : (1:ℝ)<2)))

theorem product_iff (h : InteriorBound c k) (hk : 0 < k)
    (hp : paired Q R) (hs : State M) (hx : 0 < smallMean Q R M) (hc : largeMean Q R M ≤ c) :
    defect Q R M = 0 ↔ M = productOfMarginals M := by
  refine ⟨fun eq => ?_,fun ht => product_zero hs ht Q R⟩
  have hr : 0 < regionalRate k Q R M := by
    have hpos : 0 < 1-largeMean Q R M^2 := by
      linarith only [sq_pos_of_pos hx,Bloch.mean_bound hp.1 hs]
    exact mul_pos (mul_pos hk (sq_pos_of_pos hx)) hpos
  have bound := regional_bound Q R hs hk.le (quantitative h hp hs hc)
  rw [eq] at bound
  exact (subadditivity hs).2.mp (le_antisymm
    (nonpos_of_mul_nonpos_right bound (div_pos hr (by positivity))) (subadditivity hs).1)

theorem classification (h : InteriorBound c k) (hk : 0 < k)
    (hp : paired Q R) (hs : State M) (hc : largeMean Q R M ≤ c) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M := by
  rcases (mean_order Q R M).1.eq_or_lt with he|hx
  · exact fair_classification hp hs he.symm
  exact ⟨fun e => Or.inl ((product_iff h hk hp hs hx hc).mp e),sufficient_equality hs hp⟩

end CQC.Cover.Application.Upper
