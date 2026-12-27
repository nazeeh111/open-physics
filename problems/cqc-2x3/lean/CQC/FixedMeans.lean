import CQC.StateBlend
import CQC.ClosedSmall

/-! Transfer any interior estimate at a specified pair of qubit
means to every rank at that same point. The perturbation keeps
both signed means exactly fixed, even at a rectangle corner. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Cover.Physical.Limits CQC.Cover.Relative CQC.Cover.Boundary
open CQC.Entropy Filter Topology
open scoped Matrix ComplexOrder

variable {Q R : Setting} {M : Mat AB} {k : ℝ}

theorem ordered_sum (Q R : Setting) (M : Mat AB) :
    mean (bornTable Q M)^2 + mean (bornTable R M)^2 =
    smallMean Q R M^2 + largeMean Q R M^2 := by
  unfold smallMean largeMean
  rcases le_total |mean (bornTable Q M)| |mean (bornTable R M)| with h|h
  · rw [min_eq_left h,max_eq_right h,sq_abs,sq_abs]
  rw [min_eq_right h,max_eq_left h,sq_abs,sq_abs,add_comm]

theorem fixed_means (hp : paired Q R) (hs : State M)
    (hd : smallMean Q R M^2 + largeMean Q R M^2 < 1)
    (estimate : Regional k (smallMean Q R M) (largeMean Q R M)) :
    k * reserve Q R M ≤ Real.log 2 * defect Q R M := by
  let a := mean (bornTable Q M)
  let b := mean (bornTable R M)
  let T := plane Q.first R.first a b
  have ht : a^2+b^2 < 1 := (ordered_sum Q R M).trans_lt hd
  have hn : Interior (seed T) :=
    seed_full (plane_hermitian _ _ _ _) (plane_trace _ _ _ _) (plane_square hp.1 a b) ht
  have hq : mean (bornTable Q (seed T)) = a := (seed_means hp a b).1
  have hr : mean (bornTable R (seed T)) = b := (seed_means hp a b).2
  refine le_of_tendsto_of_tendsto' ((reserve_limit hs hn Q R).const_mul k)
    ((defect_limit hs hn Q R).const_mul (Real.log 2)) ?_
  intro n
  apply estimate Q R (Limits.path M (seed T) n) hp (Limits.interior hs hn n)
  · rw [smallMean,smallMean,Limits.path,mean_blend Q M _ _ hq,mean_blend R M _ _ hr]
  rw [largeMean,largeMean,Limits.path,mean_blend Q M _ _ hq,mean_blend R M _ _ hr]

theorem fixed_classification (hp : paired Q R) (hs : State M) (hk : 0 < k)
    (hd : smallMean Q R M^2 + largeMean Q R M^2 < 1)
    (estimate : 0 < smallMean Q R M → Regional k (smallMean Q R M) (largeMean Q R M)) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  rcases (mean_order Q R M).1.eq_or_lt with he|hx
  · exact ⟨fair_information hp.1 hs he.symm,fair_classification hp hs he.symm⟩
  have hq := fixed_means hp hs hd (estimate hx)
  have hh := (mul_nonneg hk.le (reserve_nonnegative Q R hs)).trans hq
  have hn := nonneg_of_mul_nonneg_right hh (Real.log_pos (by norm_num : (1:ℝ) < 2))
  refine ⟨sub_nonneg.mp hn,?_,sufficient_equality hs hp⟩
  intro hz
  have hl : 0 < 1-largeMean Q R M^2 := by linarith only [hd,sq_nonneg (smallMean Q R M)]
  have hr : 0 < regionalRate k Q R M := mul_pos (mul_pos hk (sq_pos_of_pos hx)) hl
  have hu := regional_bound Q R hs hk.le hq
  rw [hz] at hu
  exact Or.inl ((subadditivity hs).2.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hu (div_pos hr (by positivity))) (subadditivity hs).1))

end CQC.Cover.Application
