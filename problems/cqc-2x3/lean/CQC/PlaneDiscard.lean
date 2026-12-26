import CQC.HiddenClosed

/-! Dropping the unused Bloch coordinate. For the unweighted estimate
the directional quadratic form splits into a radial part and a
nonnegative angular term. No subdivision of a disk is needed. -/
noncomputable section
namespace CQC.Hidden
open Finset

theorem zero_axis {s : ℝ} (hs : 0 < s) (ht : s < 1) : 0 ≤ axis s := by
  obtain ⟨hD,hD',_⟩ := strip hs ht
  have hf := f_mono le_rfl hs.le ht
  rw [show f 0 = 1 by norm_num [f, MomentLift.H]] at hf
  refine sub_nonneg.mpr (le_trans ?_ hf)
  rw [div_le_iff₀ (denom_pos hs ht),one_mul]
  have h1 : 4 * (D s)^2 ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h1 hs.le,
    mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hD'.le)]

theorem zero_minor : MinorTest 0 := by
  intro u v hv hs a b h
  let s := u^2+v^2
  let r := Real.sqrt s
  have hp : 0 < s := add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have er : r^2 = s := Real.sq_sqrt hp.le
  have ha := axis_test (u := r) (c := 0)
    (by rw [er]; exact hp) (by rw [er]; exact hs)
    (by rw [er]; exact zero_axis hp hs) ((u*a+v*b)/r) h
  have h1 : ((u*a+v*b)/r)^2 ≤ a^2+b^2 := by
    rw [div_pow, er, div_le_iff₀ hp]
    unfold s
    linarith only [sq_nonneg (u*b-v*a)]
  have h2 : r*((u*a+v*b)/r) = u*a+v*b := by field_simp
  simp only [diskQ, M, firstD, secondD, zero_mul, sub_zero, add_zero,
    ne_eq, not_false_eq_true, zero_pow (by decide : 2 ≠ 0), er, h2] at ha ⊢
  have hl := mul_le_mul_of_nonneg_right h1 (fp_pos hp hs).le
  unfold s at ha hl
  linarith only [ha,hl]

theorem zero_upper : Upper 0 := upper_test zero_lt_one zero_minor (fun _ => zero_axis)

theorem forget_third {ι : Type*} [Fintype ι] {x z y : ℝ} (Q : ClosedLaw ι x z y) :
    holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+z^2) ≤
    holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+z^2+y^2) := by
  simpa only [zero_mul, sub_nonneg] using closed_gain Q zero_upper

end CQC.Hidden
