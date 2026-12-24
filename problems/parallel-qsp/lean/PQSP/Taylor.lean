import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! A third-order remainder bound for the real logarithmic potential. -/
noncomputable section
namespace PQSP
open Complex Metric

theorem log_remainder (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.log (1+z) - (z - z^2/2)‖ ≤ 2 * ‖z‖^3 := by
  let s := closedBall (0 : ℂ) ‖z‖
  let f := fun x : ℂ => Complex.log (1+x) - (x - x^2/2)
  let g := fun x : ℂ => x^2/(1+x)
  have dom : ∀ x ∈ s, ‖x‖ ≤ ‖z‖ := by
    intro x hx
    simpa [s, mem_closedBall] using hx
  have der : ∀ x ∈ s, HasDerivWithinAt f (g x) s x := by
    intro x hx
    have h : 1+x ∈ slitPlane := by
      left
      simp only [add_re, one_re]
      have hw := (abs_le.mp (abs_re_le_norm x)).1
      linarith [dom x hx]
    have hd := ((hasDerivAt_id' x).const_add (1:ℂ)).clog h
    have e := hd.sub ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const 2))
    apply HasDerivAt.hasDerivWithinAt
    convert e using 1
    unfold g
    have hn := slitPlane_ne_zero h
    field_simp
    ring
  have bound : ∀ x ∈ s, ‖g x‖ ≤ 2 * ‖z‖^2 := by
    intro x hx
    have hp : 1/2 ≤ ‖1+x‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-x)
      rw [sub_neg_eq_add,norm_neg,norm_one] at h
      linarith [dom x hx]
    unfold g
    rw [norm_div, norm_pow, div_le_iff₀ (by linarith : 0 < ‖1+x‖)]
    calc
      _ ≤ ‖z‖^2 := by gcongr; exact dom x hx
      _ = 2*‖z‖^2*(1/2) := by ring
      _ ≤ _ := by gcongr
  have h0 : (0 : ℂ) ∈ s := by simp [s, mem_closedBall]
  have h1 : z ∈ s := by simp [s, mem_closedBall]
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le der bound
    (convex_closedBall _ _) h0 h1
  have ef : f 0 = 0 := by simp [f]
  rw [ef, sub_zero, sub_zero] at e
  rw [show 2 * ‖z‖^3 = 2 * ‖z‖^2 * ‖z‖ by ring]
  exact e

def approxLog (s c z : ℂ) : ℝ :=
  Real.log ‖s-c‖ + (((c-z)/(s-c)) - ((c-z)/(s-c))^2/2).re

theorem approxLog_error {s c z : ℂ} (hne : 0 < ‖s-c‖)
    (h : ‖c-z‖ ≤ ‖s-c‖/2) :
    |Real.log ‖s-z‖ - approxLog s c z| ≤ 2*(‖c-z‖/‖s-c‖)^3 := by
  let x := (c-z)/(s-c)
  have hx : ‖x‖ ≤ 1/2 := by
    unfold x
    rw [norm_div, div_le_iff₀ hne]
    linarith
  have hx1 : 0 < ‖1+x‖ := by
    have b := norm_sub_norm_le (1:ℂ) (-x)
    rw [sub_neg_eq_add,norm_one,norm_neg] at b
    linarith
  have hr := (abs_re_le_norm _).trans (log_remainder x hx)
  rw [sub_re, log_re] at hr
  have hnorm : ‖x‖ = ‖c-z‖/‖s-c‖ := norm_div _ _
  rw [hnorm] at hr
  have eq : s-z = (s-c)*(1+x) := by
    unfold x
    rw [mul_add, mul_div_cancel₀ _ (norm_pos_iff.mp hne)]
    ring
  have val := congrArg (fun a : ℂ => Real.log ‖a‖) eq
  change Real.log ‖s-z‖ = Real.log ‖(s-c)*(1+x)‖ at val
  rw [norm_mul, Real.log_mul hne.ne' hx1.ne'] at val
  change |Real.log ‖s-z‖ - (Real.log ‖s-c‖ + (x - x^2/2).re)| ≤ _
  rw [val, add_sub_add_left_eq_sub]
  exact hr

end PQSP
