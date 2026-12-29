import CQC.OrbitFrame
import Mathlib.Analysis.InnerProductSpace.Basic

/-! An arbitrary direction and its perpendicular offset give a
two-coordinate view of the full measurement. No basis choices
are needed at the origin or on a diameter. -/
noncomputable section
namespace CQC.Orbit
open Finset
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 2400000

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {w : ι → ℝ} {n : ι → E} {d : ℝ} {e h : E}

structure Measurement (w : ι → ℝ) (n : ι → E) (d : ℝ) : Prop where
  weights : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  mean : ∀ v : E, avg w (fun i => ⟪n i, v⟫) = 0
  ball : ∀ i, ‖n i‖ ≤ 1
  moment : ∀ v : E, avg w (fun i => ⟪n i, v⟫ ^ 2) ≤ d*‖v‖^2

def unitVec (v : E) := ‖v‖⁻¹ • v

theorem unitVec_norm (v : E) : ‖unitVec v‖ = if v = 0 then 0 else 1 := by
  by_cases h0 : v = 0
  · simp [h0,unitVec]
  rw [if_neg h0,unitVec,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]

theorem unitVec_mul (v : E) : ‖v‖ • unitVec v = v := by
  by_cases h0 : v = 0
  · simp [h0]
  rw [unitVec,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0),one_smul]

theorem norm_two (he : ‖e‖ = 1) (ho : ⟪e,h⟫ = 0) (a b : ℝ) :
    ‖a • e + b • h‖^2 = a^2+b^2*‖h‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,he,mul_pow,mul_pow,sq_abs,sq_abs]
  ring

theorem norm_le_two (he : ‖e‖ = 1) (ho : ⟪e,h⟫ = 0) (hh : ‖h‖ ≤ 1) (a b : ℝ) :
    ‖a • e + b • h‖^2 ≤ a^2+b^2 := by
  rw [norm_two he ho]
  have k : ‖h‖^2 ≤ 1 := by nlinarith only [hh,norm_nonneg h]
  linarith only [mul_le_of_le_one_right (sq_nonneg b) k]

theorem inner_pair (he : ‖e‖ = 1) (ho : ⟪e,h⟫ = 0) (hh : ‖h‖ ≤ 1)
    {v : E} (hv : ‖v‖ ≤ 1) : ⟪v,e⟫^2+⟪v,h⟫^2 ≤ 1 := by
  let u := ⟪v,e⟫ • e + ⟪v,h⟫ • h
  have hy : ⟪v,u⟫ = ⟪v,e⟫^2+⟪v,h⟫^2 := by
    unfold u
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    ring
  have hz : ⟪v,e⟫^2+⟪v,h⟫^2 ≤ ‖u‖ := hy.symm.trans_le
    ((real_inner_le_norm v u).trans (mul_le_of_le_one_left (norm_nonneg u) hv))
  have hw : ‖u‖^2 ≤ ⟪v,e⟫^2+⟪v,h⟫^2 := norm_le_two he ho hh _ _
  have : ‖u‖ ≤ 1 := by nlinarith only [hw,hz]
  exact hz.trans this

theorem Measurement.view (m : Measurement w n d) (hd : 0 ≤ d)
    (he : ‖e‖ = 1) (ho : ⟪e,h⟫ = 0) (hh : ‖h‖ ≤ 1) :
    View w (fun i => ⟪n i,e⟫) (fun i => ⟪n i,h⟫) d := by
  refine ⟨m.weights,m.total,m.mean _,m.mean _,fun i => inner_pair he ho hh (m.ball i),?_⟩
  intro a b
  have t := (m.moment (a • e + b • h)).trans
    (mul_le_mul_of_nonneg_left (norm_le_two he ho hh a b) hd)
  simpa only [inner_add_right,real_inner_smul_right] using t

end CQC.Orbit
#print axioms CQC.Orbit.unitVec_norm
#print axioms CQC.Orbit.unitVec_mul
#print axioms CQC.Orbit.norm_two
#print axioms CQC.Orbit.norm_le_two
#print axioms CQC.Orbit.inner_pair
#print axioms CQC.Orbit.Measurement.view
