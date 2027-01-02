import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The logarithmic interpolation

The chord of the exponential gives a two-point weighted estimate.
Apply it after subtracting the same logarithm from both exponents.
Only strictly positive arguments are used in logarithmic estimates.
-/

noncomputable section
open Real
namespace Alignment

def clip (T t : ℝ) : ℝ := -log (max t (exp (-T)))

def taper (T r : ℝ) : ℝ := max 0 (1-2*log (1+r*exp T)/T)

variable {r v t T : ℝ}

theorem clip_bounds (hT : 1 ≤ T) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ clip T t ∧ clip T t ≤ T ∧ t ≤ exp (-clip T t) ∧ 1-t ≤ clip T t := by
  have a := lt_of_lt_of_le (exp_pos (-T)) (le_max_right t (exp (-T)))
  have b : exp (-T) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have c := log_le_log a (max_le ht' b)
  rw [log_one] at c
  have d := log_le_log (exp_pos (-T)) (le_max_right t (exp (-T)))
  rw [log_exp] at d
  unfold clip
  refine ⟨neg_nonneg.mpr c,by linarith only [d],?_,?_⟩
  · rw [neg_neg,exp_log a]
    exact le_max_left _ _
  · rcases le_total t (exp (-T)) with h|h
    · rw [max_eq_right h,log_exp]
      linarith only [hT,ht]
    · rw [max_eq_left h]
      linarith only [log_le_sub_one_of_pos (lt_of_lt_of_le (exp_pos _) h)]

theorem exp_tangent (x z : ℝ) : exp z * (x-z+1) ≤ exp x := by
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp (x-z)) (exp_pos z).le).trans_eq ?_
  rw [← exp_add,add_sub_cancel]

theorem exp_segment (x : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    exp (r*x) ≤ 1-r+r*exp x := by
  have a := mul_le_mul_of_nonneg_left (exp_tangent 0 (r*x)) (sub_nonneg.mpr hu)
  rw [exp_zero] at a
  have b := mul_le_mul_of_nonneg_left (exp_tangent x (r*x)) hr
  linarith only [a,b]

theorem log_growth (T : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    r*T ≤ log (1+r*exp T) := by
  have a := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr (exp_pos T).le)
  exact (le_log_iff_exp_le a).mpr ((exp_segment T hr hu).trans (by linarith only [hr]))

theorem chord_exp (hT : 0 < T) (hr : 0 ≤ r) (hu : r ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ T) :
    1-r+r*exp v ≤ exp (v/T*log (1+r*exp T)) := by
  let L := log (1+r*exp T)
  let p := v/T
  have a := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr (exp_pos T).le)
  have p0 : 0 ≤ p := div_nonneg hv hT.le
  have p1 : p ≤ 1 := (div_le_one hT).mpr hv'
  have b : (1-r)*exp (-L)+r*exp (T-L) ≤ 1 := by
    have e : (1-r)*exp (-L)+r*exp (T-L) = (1-r+r*exp T)/(1+r*exp T) := by
      rw [exp_neg,exp_sub,show exp L = 1+r*exp T from exp_log a]
      ring
    rw [e]
    exact (div_le_one a).mpr (by linarith only [hr])
  have c := mul_le_mul_of_nonneg_left (exp_segment (-L) p0 p1) (sub_nonneg.mpr hu)
  have d := mul_le_mul_of_nonneg_left (exp_segment (T-L) p0 p1) hr
  have e : exp (-(p*L))*(1-r+r*exp v) =
      (1-r)*exp (p*(-L))+r*exp (p*(T-L)) := by
    have u : p*T = v := div_mul_cancel₀ _ hT.ne'
    rw [mul_neg,mul_sub,u,sub_eq_add_neg v,exp_add]
    ring
  have f : exp (-(p*L))*(1-r+r*exp v) ≤ 1 := by
    rw [e]
    linarith only [c,d,mul_le_mul_of_nonneg_left b p0]
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos (p*L)),mul_one] at f
  exact f

theorem chord (hT : 0 < T) (hr : 0 ≤ r) (hu : r < 1) (hv : 0 ≤ v) (hv' : v ≤ T) :
    log ((1-r)*exp (-v)+r) ≤ -v+(v/T)*log (1+r*exp T) := by
  have h := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu) (exp_pos (-v))) hr
  have e : (1-r)*exp (-v)+r = exp (-v)*(1-r+r*exp v) := by
    rw [exp_neg]
    field_simp
  rw [log_le_iff_le_exp h, e, exp_add]
  exact mul_le_mul_of_nonneg_left (chord_exp hT hr hu.le hv hv') (exp_pos _).le

end Alignment
