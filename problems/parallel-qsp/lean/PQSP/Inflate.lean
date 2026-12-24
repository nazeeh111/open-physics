import PQSP.Power

/-! At any point of the interval, all distances shorter than a common
radius can be enlarged simultaneously at a controlled cost. -/
noncomputable section
namespace PQSP
namespace Exchange
open Finset Complex Metric
open scoped ComplexConjugate

variable {ι : Type*}

def reciprocal (z : ι → ℂ) (s : Finset ι) (w : ℂ) : ℂ :=
  ∏ i ∈ s, (w^2+1-2*w*z i)

lemma reciprocal_analytic (z : ι → ℂ) (s : Finset ι) :
    Differentiable ℂ (reciprocal z s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : reciprocal z ∅ = fun _ => 1 := by funext; simp [reciprocal]
    rw [e]; exact differentiable_const _
  | @insert i s hi ih =>
    have e : reciprocal z (insert i s) =
        fun w => (w^2+1-2*w*z i)*reciprocal z s w := by
      funext; simp [reciprocal,hi]
    rw [e]
    exact Differentiable.mul (((differentiable_id.pow 2).add (differentiable_const _)).sub
      (((differentiable_const _).mul differentiable_id).mul_const _)) ih

lemma reciprocal_formula (z : ι → ℂ) (s : Finset ι) {w u : ℂ}
    (he : w^2+1=2*u*w) :
    ‖reciprocal z s w‖ = (2*‖w‖)^s.card * ∏ i ∈ s, ‖u-z i‖ := by
  unfold reciprocal
  rw [norm_prod,← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [he,show 2*u*w-2*w*z i=2*w*(u-z i) by ring,norm_mul,norm_mul]
  norm_num

lemma reciprocal_max {z : ι → ℂ} {s : Finset ι} {B : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → values z s t ≤ B) {u w : ℂ} (hw : Lift u w) :
    ‖w‖^s.card * (∏ i ∈ s, ‖u-z i‖) ≤ B := by
  have hmax : ‖reciprocal z s w‖ ≤ (2:ℝ)^s.card * B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_closedBall (x := (0:ℂ)) (r := 1))
      (reciprocal_analytic z s).diffContOnCl ?_ (subset_closure ?_)
    · intro t ht
      have he : ‖t‖ = 1 := by
        rw [frontier_closedBall _ (by norm_num : (1:ℝ) ≠ 0), mem_sphere, dist_zero_right] at ht
        exact ht
      have hp : t*conj t = 1 := by
        rw [Complex.mul_conj,← Complex.sq_norm,he]
        norm_num
      have hs : t+conj t = 2*(t.re:ℂ) := by
        apply Complex.ext <;> simp
        ring
      have ht' : t^2+1=2*(t.re:ℂ)*t := by rw [← hs, ← hp]; ring
      rw [reciprocal_formula _ _ ht',he,mul_one]
      exact mul_le_mul_of_nonneg_left (h _ ((abs_re_le_norm t).trans he.le)) (by positivity)
    · rw [mem_closedBall,dist_zero_right]
      exact hw.2.1
  rw [reciprocal_formula _ _ hw.2.2,mul_pow,mul_assoc] at hmax
  exact le_of_mul_le_mul_left hmax (by positivity)

lemma lift_near {x : ℝ} (hx : |x| ≤ 1) {u w : ℂ} (hw : Lift u w)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hu : ‖u-(x:ℂ)‖ ≤ q^2/12) :
    1 ≤ (1+q/2)*‖w‖ := by
  obtain ⟨t,ht,rfl⟩ := unit_point hx
  have h1 : 1-‖w‖ ≤ ‖t-w‖ := by
    simpa [ht] using norm_sub_norm_le t w
  have h2 : 1-‖w‖ ≤ ‖conj t-w‖ := by
    simpa [ht] using norm_sub_norm_le (conj t) w
  have h3 := sub_nonneg.mpr hw.2.1
  have h4 : (1-‖w‖)^2 ≤ 2*‖w‖*(q^2/12) := by
    rw [sq]
    have h5 := mul_le_mul h1 h2 h3 (norm_nonneg _)
    change _ ≤ factor w t at h5
    rw [unit_factor hw ht,norm_sub_rev] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have h6 : 2/3 ≤ ‖w‖ := by
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq1 (n := 2)) (norm_nonneg w),
      sq_nonneg (‖w‖-2/3)]
  have he : 2*‖w‖*(q^2/12) ≤ (q*‖w‖/2)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h6 (mul_nonneg (sq_nonneg q) (norm_nonneg w))]
  have h7 : 1-‖w‖ ≤ q*‖w‖/2 := le_of_sq_le_sq (h4.trans he) (by positivity)
  linarith

private theorem half_log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

lemma nearby_bound {z : ι → ℂ} {s : Finset ι} {B : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → values z s t ≤ B)
    {x : ℝ} (hx : |x| ≤ 1) {u : ℂ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    {j : ℕ} (he : s.card*q = (j:ℝ)) (hu : ‖u-(x:ℂ)‖ ≤ q^2/12) :
    (∏ i ∈ s, ‖u-z i‖) ≤ 2^j * B := by
  obtain ⟨w,hw⟩ := lift_exists u
  have ha := reciprocal_max h hw
  have hb := one_le_pow₀ (n := s.card) (lift_near hx hw hq hq1 hu)
  rw [mul_pow] at hb
  have hc : (1+q/2)^s.card ≤ (2:ℝ)^j := by
    calc
      _ ≤ (Real.exp (q/2))^s.card :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (q/2)]) _
      _ = (Real.exp (1/2))^j := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← he]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le
        ((Real.exp_le_exp.mpr half_log_two).trans_eq (Real.exp_log (by norm_num))) _
  refine (le_mul_of_one_le_left (prod_nonneg fun _ _ => norm_nonneg _) hb).trans ?_
  rw [mul_assoc]
  exact mul_le_mul hc ha (mul_nonneg (by positivity) (prod_nonneg fun _ _ => norm_nonneg _))
    (by positivity)

end Exchange
end PQSP
