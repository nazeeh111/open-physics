import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A one-sided forced-oscillator test

The derivative of the sine-kernel expression proves the Duhamel estimate
without any assumptions on a trajectory outside the comparison interval.
-/
noncomputable section
open Set Real
open scoped RealInnerProductSpace

namespace Saari.Shell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A zero of the free oscillator within a quarter period is incompatible with
a residual strictly smaller than the length at the end of the interval. -/
theorem oscillator_test {T : ℝ} (hT : 0 ≤ T) (hπ : T ≤ π/2)
    (y v f : ℝ → E)
    (hy : ∀ s ∈ Icc 0 T, HasDerivWithinAt y (v s) (Icc 0 T) s)
    (hv : ∀ s ∈ Icc 0 T, HasDerivWithinAt v (f s) (Icc 0 T) s)
    (hzero : cos T • y 0 + sin T • v 0 = 0)
    (hsmall : ∀ s ∈ Icc 0 T, ‖f s + y s‖ < ‖y T‖) : False := by
  have hlen : 0 < ‖y T‖ := lt_of_le_of_lt (norm_nonneg _) (hsmall 0 (left_mem_Icc.mpr hT))
  rcases eq_or_lt_of_le hT with he | hpos
  · subst T
    simp only [cos_zero, sin_zero, one_smul, zero_smul, add_zero] at hzero
    simp [hzero] at hlen
  let M := ‖y T‖^2
  let W (s : ℝ) := cos (T-s) * (⟪y s, y T⟫ - M) + sin (T-s) * ⟪v s, y T⟫
  let L (s : ℝ) := sin (T-s) * (⟪f s + y s, y T⟫ - M)
  have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt W (L s) (Icc 0 T) s := by
    intro s hs
    have hc := (hasDerivAt_id' s).const_sub T
    have hc' := hc.cos.hasDerivWithinAt (s := Icc 0 T)
    have hs' := hc.sin.hasDerivWithinAt (s := Icc 0 T)
    have hz := hasDerivWithinAt_const s (Icc 0 T) (y T)
    have hy' := (hy s hs).inner ℝ hz
    have hv' := (hv s hs).inner ℝ hz
    convert (hc'.mul (hy'.sub_const M)).add (hs'.mul hv') using 1
    simp only [L, inner_add_left, inner_zero_right]
    ring
  have hanti : StrictAntiOn W (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 T)
    · exact fun s hs => (hd s hs).continuousWithinAt
    · intro s hs
      rw [((hd s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
      rw [interior_Icc] at hs
      apply mul_neg_of_pos_of_neg
      · exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs.2) (by linarith [hs.1, Real.pi_pos])
      · apply sub_neg.mpr
        have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
        have h := mul_lt_mul_of_pos_right (hsmall s hs') hlen
        rw [← sq] at h
        exact (real_inner_le_norm _ _).trans_lt h
  have hi := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hpos
  have he := congrArg (fun w : E => ⟪w, y T⟫) hzero
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at he
  have hn := mul_nonneg (Real.cos_nonneg_of_mem_Icc
    (show T ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos], hπ⟩)) (sq_nonneg ‖y T‖)
  simp only [W, M, sub_self, sub_zero, Real.sin_zero, Real.cos_zero, one_mul, zero_mul,
    add_zero, real_inner_self_eq_norm_sq] at hi
  linarith

end Saari.Shell
