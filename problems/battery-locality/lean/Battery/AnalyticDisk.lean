import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Data.Complex.ExponentialBounds

/-!
# Interpolation from the real diameter of a disk

An operator-valued holomorphic function bounded by `exp a` on the unit disk and by one
on its real diameter grows at most as `exp (2 * a * ‖z‖)`. A Schwarz estimate for its odd
part controls the difference between opposite points on a smaller disk.
-/

open Metric Set Complex

namespace Battery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Analytic input supplied by the flag construction. -/
structure DiskBounds (a : ℝ) (F : ℂ → E) : Prop where
  holo : DifferentiableOn ℂ F (closedBall 0 1)
  disk : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ Real.exp a
  diameter : ∀ z, ‖z‖ ≤ 1 → z.im = 0 → ‖F z‖ ≤ 1

namespace DiskBounds

variable {a : ℝ} {F : ℂ → E}

/-- Harmonic majorant on either closed half-disk, with sign `s = ±1`. -/
theorem half (h : DiskBounds a F) (ha : 0 ≤ a) {s : ℝ} (hs : s ^ 2 = 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hzs : 0 ≤ s * z.im) :
    ‖F z‖ ≤ Real.exp (a * (2 * (s * z.im) + z.re ^ 2 - z.im ^ 2)) := by
  let S : Set ℂ := {w | ‖w‖ ≤ 1}
  let T : Set ℂ := {w | 0 ≤ s * w.im}
  let U := S ∩ T
  have hSc : IsClosed S := isClosed_le continuous_norm continuous_const
  have hTc : IsClosed T := isClosed_le continuous_const (continuous_const.mul continuous_im)
  have hUc : IsClosed U := hSc.inter hTc
  have hUsub : U ⊆ closedBall 0 1 := by
    intro w hw
    simpa only [mem_closedBall, dist_zero_right] using (show ‖w‖ ≤ 1 from hw.1)
  let P : ℂ → ℂ := fun w => exp ((a : ℂ) * ((2 * (s : ℂ)) * I * w - w ^ 2))
  have hP : Differentiable ℂ P := by
    unfold P
    fun_prop
  have hPf : DiffContOnCl ℂ (fun w => P w • F w) U :=
    hUc.diffContOnCl_iff.mpr (hP.differentiableOn.smul (h.holo.mono hUsub))
  have hiff (w : ℂ) : ‖P w • F w‖ ≤ 1 ↔
      ‖F w‖ ≤ Real.exp (a * (2 * (s * w.im) + w.re ^ 2 - w.im ^ 2)) := by
    have hre : ((a : ℂ) * ((2 * (s : ℂ)) * I * w - w ^ 2)).re =
        -(a * (2 * (s * w.im) + w.re ^ 2 - w.im ^ 2)) := by
      simp only [pow_two, mul_re, mul_im, sub_re, ofReal_re, ofReal_im, I_re, I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    unfold P
    rw [norm_smul, Complex.norm_exp, hre, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  refine (hiff z).mp (Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset hUsub) hPf ?_ (subset_closure ⟨hz, hzs⟩))
  intro w hw
  apply (hiff w).mpr
  have hwU := hUc.frontier_subset hw
  have hw1 : ‖w‖ ≤ 1 := hwU.1
  have hsw : 0 ≤ s * w.im := hwU.2
  have hsq : (s * w.im) ^ 2 = w.im ^ 2 := by rw [mul_pow, hs, one_mul]
  have hnorm : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, sq, sq]
  rcases frontier_inter_subset S T hw with hb | hb
  · have h1 : ‖w‖ = 1 := frontier_le_subset_eq continuous_norm continuous_const hb.1
    have hu : s * w.im ≤ 1 := by nlinarith [sq_nonneg w.re]
    refine (h.disk w hw1).trans (Real.exp_le_exp.mpr ?_)
    have hlow : 1 ≤ 2 * (s * w.im) + w.re ^ 2 - w.im ^ 2 := by
      nlinarith [mul_nonneg hsw (sub_nonneg.mpr hu)]
    exact le_mul_of_one_le_right ha hlow
  · have hs0 : 0 = s * w.im :=
      frontier_le_subset_eq continuous_const (continuous_const.mul continuous_im) hb.2
    have hw0 : w.im = 0 := by nlinarith
    refine (h.diameter w hw1 hw0).trans (Real.one_le_exp_iff.mpr ?_)
    rw [hw0, mul_zero, mul_zero, zero_add, zero_pow (by decide), sub_zero]
    positivity

/-- Uniform radial estimate, obtained without a dependence on the ambient dimension. -/
theorem radial (h : DiskBounds a F) (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖F z‖ ≤ Real.exp (2 * a * ‖z‖) := by
  have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, sq, sq]
  have aux (s : ℝ) (hs : s ^ 2 = 1) (hsz : 0 ≤ s * z.im) :
      ‖F z‖ ≤ Real.exp (2 * a * ‖z‖) := by
    have hsq : (s * z.im) ^ 2 = z.im ^ 2 := by rw [mul_pow, hs, one_mul]
    have hle : s * z.im ≤ ‖z‖ := by nlinarith [sq_nonneg z.re, norm_nonneg z]
    have hx : 2 * (s * z.im) + z.re ^ 2 - z.im ^ 2 ≤ 2 * ‖z‖ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hle)
        (show 0 ≤ 2 - ‖z‖ - s * z.im by linarith), sq_nonneg z.im]
    refine (h.half ha hs hz hsz).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_comm 2 a, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx ha
  rcases le_total 0 z.im with hi | hi
  · exact aux 1 (by norm_num) (by simpa)
  · exact aux (-1) (by norm_num) (by simpa)

/-- On a disk of radius `1 / (2a)` the norm is less than `11 / 4`. Schwarz's lemma
for the odd difference then bounds the skew part without an additive constant. -/
theorem opposite (h : DiskBounds a F) (ha : 1 ≤ a) {z : ℂ}
    (hz : a * ‖z‖ ≤ 1 / 4) : ‖F z - F (-z)‖ ≤ 11 * a * ‖z‖ := by
  have ha0 : 0 < a := by linarith
  let r := 1 / (2 * a)
  have hr1 : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * a)).mpr (by linarith)
  have hz' : z ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right]
    exact (lt_div_iff₀ (by positivity : 0 < 2 * a)).mpr (by nlinarith)
  have hsub : ball (0 : ℂ) r ⊆ closedBall 0 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hr1)
  have hneg : MapsTo (fun w : ℂ => -w) (ball 0 r) (ball 0 r) := by
    intro w hw
    simpa only [mem_ball, dist_zero_right, norm_neg] using hw
  have hsmall (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : ‖F w‖ < 11 / 4 := by
    have hw1 : ‖w‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hsub hw
    have hw2 : 2 * a * ‖w‖ < 1 := by
      rw [mem_ball, dist_zero_right] at hw
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity : 0 < 2 * a)).mp hw
    exact (h.radial ha0.le hw1).trans_lt ((Real.exp_lt_exp.mpr hw2).trans
      (Real.exp_one_lt_d9.trans (by norm_num)))
  let g : ℂ → E := fun w => F w - F (-w)
  have hg : DifferentiableOn ℂ g (ball 0 r) :=
    (h.holo.mono hsub).sub ((h.holo.mono hsub).comp
      (show Differentiable ℂ (fun w : ℂ => -w) from differentiable_id.neg).differentiableOn hneg)
  have hg0 : g 0 = 0 := by simp [g]
  have hm : MapsTo g (ball 0 r) (ball (g 0) (11 / 2)) := by
    intro w hw
    rw [mem_ball, hg0, dist_zero_right]
    exact (norm_sub_le (F w) (F (-w))).trans_lt
      (by linarith [hsmall w hw, hsmall (-w) (hneg hw)])
  have hbound := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hm hz'
  rw [hg0, dist_zero_right, dist_zero_right, show 11 / 2 / r = 11 * a by
    unfold r
    rw [div_div_eq_mul_div]
    ring] at hbound
  exact hbound

end DiskBounds
end Battery
