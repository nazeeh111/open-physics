import PQSP.Inflate

/-! Reflection in a circle gives a finite product form of the zero count. -/
noncomputable section
namespace PQSP.Exchange
open Finset Complex Metric
open scoped ComplexConjugate

variable {ι : Type*}

def reflect (a : ℂ) (r : ℝ) (w : ℂ) : ℂ :=
  if ‖a‖ ≤ r then ((r:ℂ)^2 - conj a*w)/(r:ℂ) else w-a

lemma reflect_zero (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖reflect a r 0‖ = max ‖a‖ r := by
  unfold reflect
  have h : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  split
  next he =>
    rw [max_eq_right he, mul_zero, sub_zero, sq, mul_div_cancel_right₀ _ h,
      Complex.norm_real,Real.norm_eq_abs, abs_of_pos hr]
  next he => rw [max_eq_left (le_of_not_ge he),zero_sub,norm_neg]

lemma reflect_boundary (a : ℂ) {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ = r) :
    ‖reflect a r w‖ = ‖w-a‖ := by
  unfold reflect
  split
  · have he : w * conj w = (r:ℂ)^2 := by
      rw [Complex.mul_conj,← Complex.sq_norm,hw,Complex.ofReal_pow]
    have hn : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    have h : (r:ℂ)^2 - conj a*w = w*conj (w-a) := by
      rw [map_sub,mul_sub,he,mul_comm (conj a)]
    rw [norm_div,h,norm_mul,norm_conj,hw,hn,mul_div_cancel_left₀ _ hr.ne']
  · rfl

def localPoly (z : ι → ℂ) (s : Finset ι) (x : ℝ) (r : ℝ) (w : ℂ) :=
  ∏ i ∈ s, reflect (z i - (x:ℂ)) r w

lemma local_analytic (z : ι → ℂ) (s : Finset ι) (x r : ℝ) :
    Differentiable ℂ (localPoly z s x r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : localPoly z ∅ x r = fun _ => 1 := by funext; simp [localPoly]
    rw [e]; exact differentiable_const _
  | @insert i s hi ih =>
    have e : localPoly z (insert i s) x r =
        fun t => reflect (z i - (x:ℂ)) r t * localPoly z s x r t := by
      funext; simp [localPoly,hi]
    rw [e]
    refine Differentiable.mul ?_ ih
    unfold reflect
    by_cases h : ‖z i-(x:ℂ)‖ ≤ r
    · simp only [if_pos h]
      exact ((differentiable_const _).sub
        ((differentiable_const _).mul differentiable_id)).div_const _
    · simp only [if_neg h]
      exact differentiable_id.sub (differentiable_const _)

theorem enlarged_bound {z : ι → ℂ} {s : Finset ι} {B : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → values z s t ≤ B)
    {x : ℝ} (hx : |x| ≤ 1) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {j : ℕ} (he : s.card*q = (j:ℝ)) :
    (∏ i ∈ s, max ‖(x:ℂ)-z i‖ (q^2/12)) ≤ 2^j * B := by
  let r := q^2/12
  have hr : 0 < r := by unfold r; positivity
  have hh : ‖localPoly z s x r 0‖ ≤ 2^j * B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_closedBall (x := (0:ℂ)) (r := r))
      (local_analytic z s x r).diffContOnCl ?_ (subset_closure ?_)
    · intro t ht
      have et : ‖t‖ = r := by
        rw [frontier_closedBall _ hr.ne',mem_sphere,dist_zero_right] at ht
        exact ht
      have ht' : ‖t+(x:ℂ)-(x:ℂ)‖ ≤ q^2/12 := by rw [add_sub_cancel_right]; exact et.le
      refine le_trans ?_ (nearby_bound h hx hq.le hq1 he ht')
      rw [localPoly,norm_prod]
      exact le_of_eq (prod_congr rfl fun i _ => by
        rw [reflect_boundary _ hr et,sub_sub_eq_add_sub])
    · rw [mem_closedBall,dist_self]
      exact hr.le
  rw [localPoly,norm_prod] at hh
  exact le_trans (le_of_eq (prod_congr rfl fun i _ => by
    rw [reflect_zero _ hr,norm_sub_rev])) hh
end PQSP.Exchange
