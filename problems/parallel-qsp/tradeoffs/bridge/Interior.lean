import PQSP.Enlarge

/-! The inner inverse Joukowski coordinate gives a linear estimate
at a positive distance from the endpoints. The reflection on the
boundary of the disk follows PQSP.Enlarge in the pinned library. -/
noncomputable section
open Finset PQSP PQSP.Exchange Complex Metric
open scoped ComplexConjugate
namespace Tradeoffs.Exchange

private lemma separated_chords {t w : ℂ} (ht : ‖t‖ = 1) :
    Real.sqrt (1-|t.re|) ≤ max ‖t-w‖ ‖conj t-w‖ := by
  have ht2 : t.re*t.re+t.im*t.im=1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,ht]
    norm_num
  have hs : Real.sqrt (1-|t.re|) ≤ |t.im| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [sq_abs]
    have ha : |t.re| ≤ 1 := (abs_re_le_norm t).trans ht.le
    nlinarith [sq_abs t.re,mul_le_mul_of_nonneg_left ha (abs_nonneg t.re)]
  have hd : 2*|t.im| ≤ ‖t-conj t‖ := by
    have hh := abs_im_le_norm (t-conj t)
    rwa [sub_im,conj_im,sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have h := norm_sub_le (t-w) (conj t-w)
  rw [sub_sub_sub_cancel_right] at h
  exact hs.trans (by linarith [le_max_left ‖t-w‖ ‖conj t-w‖, le_max_right ‖t-w‖ ‖conj t-w‖])

lemma lift_interior {x : ℝ} (hx : |x| ≤ 1) {u w : ℂ} (hw : Lift u w)
    {a : ℝ} (ha : 0 < a) (hs : a ≤ Real.sqrt (1-|x|))
    {q : ℝ} (hu : ‖u-(x:ℂ)‖ ≤ a*q/4) :
    1 ≤ (1+q/2)*‖w‖ := by
  obtain ⟨t,ht,rfl⟩ := unit_point hx
  have h1 : 1-‖w‖ ≤ ‖t-w‖ := by
    simpa [ht] using norm_sub_norm_le t w
  have h2 : 1-‖w‖ ≤ ‖conj t-w‖ := by
    simpa [ht] using norm_sub_norm_le (conj t) w
  have h3 := hs.trans (separated_chords (w := w) ht)
  have h4 : (1-‖w‖)*a ≤ factor w t := by
    unfold factor
    rcases le_max_iff.mp h3 with h|h
    · rw [mul_comm]
      exact mul_le_mul h h2 (sub_nonneg.mpr hw.2.1) (norm_nonneg _)
    · exact mul_le_mul h1 h ha.le (norm_nonneg _)
  rw [unit_factor hw ht,norm_sub_rev] at h4
  have hh := h4.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  apply le_of_mul_le_mul_right _ ha
  linarith only [hh]

variable {ι : Type}

lemma near_interior {z : ι → ℂ} {s : Finset ι} {B : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → values z s t ≤ B)
    {x : ℝ} (hx : |x| ≤ 1) {a : ℝ} (ha : 0 < a) (hs : a ≤ Real.sqrt (1-|x|))
    {u : ℂ} {q : ℝ} (hq : 0 ≤ q) {j : ℕ}
    (he : s.card*q = (j:ℝ)) (hu : ‖u-(x:ℂ)‖ ≤ a*q/4) :
    (∏ i ∈ s, ‖u-z i‖) ≤ 2^j * B := by
  obtain ⟨w,hw⟩ := lift_exists u
  have hv := reciprocal_max h hw
  have hb := one_le_pow₀ (n := s.card) (lift_interior hx hw ha hs hu)
  rw [mul_pow] at hb
  have hl := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at hl
  have hc : (1+q/2)^s.card ≤ (2:ℝ)^j := by
    calc
      _ ≤ (Real.exp (q/2))^s.card :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (q/2)]) _
      _ = (Real.exp (1/2))^j := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← he]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le
        ((Real.exp_le_exp.mpr (by linarith : (1:ℝ)/2 ≤ Real.log 2)).trans_eq
          (Real.exp_log (by norm_num))) _
  refine (le_mul_of_one_le_left (prod_nonneg fun _ _ => norm_nonneg _) hb).trans ?_
  rw [mul_assoc]
  exact mul_le_mul hc hv (mul_nonneg (by positivity) (prod_nonneg fun _ _ => norm_nonneg _))
    (by positivity)

theorem interior_disk {z : ι → ℂ} {s : Finset ι} {B : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → values z s t ≤ B)
    {x : ℝ} (hx : |x| ≤ 1) {a : ℝ} (ha : 0 < a) (hs : a ≤ Real.sqrt (1-|x|))
    {q : ℝ} (hq : 0 < q) {j : ℕ} (he : s.card*q = (j:ℝ)) :
    (∏ i ∈ s, max ‖(x:ℂ)-z i‖ (a*q/4)) ≤ 2^j * B := by
  let r := a*q/4
  have hr : 0 < r := by unfold r; positivity
  have hh : ‖localPoly z s x r 0‖ ≤ 2^j * B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_closedBall (x := (0:ℂ)) (r := r))
      (local_analytic z s x r).diffContOnCl ?_ (subset_closure ?_)
    · intro t ht
      have et : ‖t‖ = r := by
        rw [frontier_closedBall _ hr.ne',mem_sphere,dist_zero_right] at ht
        exact ht
      have ht' : ‖t+(x:ℂ)-(x:ℂ)‖ ≤ a*q/4 := by rw [add_sub_cancel_right]; exact et.le
      refine le_trans ?_ (near_interior h hx ha hs hq.le he ht')
      rw [localPoly,norm_prod]
      exact le_of_eq (prod_congr rfl fun i _ => by
        rw [reflect_boundary _ hr et,sub_sub_eq_add_sub])
    · rw [mem_closedBall,dist_self]
      exact hr.le
  rw [localPoly,norm_prod] at hh
  exact le_trans (le_of_eq (prod_congr rfl fun i _ => by
    rw [reflect_zero _ hr,norm_sub_rev])) hh

end Tradeoffs.Exchange
