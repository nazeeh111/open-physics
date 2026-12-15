import Battery.AnalyticDisk
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Reflection across the real diameter

Self-adjoint values on the positive real segment determine the adjoint symmetry
throughout the unit disk. The operator estimate thus needs only the positive
imaginary endpoint from the flag construction.
-/

open Complex Metric Set Filter
open scoped ComplexConjugate Topology

namespace Battery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] [StarModule ℂ E] [ContinuousStar E]

private theorem adjoint_reflection_deriv {F : ℂ → E} {d : E} {z : ℂ}
    (hf : HasDerivAt F d (conj z)) :
    HasDerivAt (fun w => star (F (conj w))) (star d) z := by
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    apply continuous_conj.continuousWithinAt.tendsto_nhdsWithin
    intro w hw
    change conj w ≠ conj z
    exact fun he => hw (isometry_conj.injective he)
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine ((continuous_star.tendsto d).comp (hf.comp ht)).congr' ?_
  refine Eventually.of_forall fun w => ?_
  simp only [Function.comp_apply, slope_def_module, star_smul, star_sub, star_inv₀,
    Complex.star_def, map_sub, conj_conj]

/-- Schwarz reflection for a function with self-adjoint values on the positive diameter. -/
theorem DiskBounds.reflection [CompleteSpace E] {a : ℝ} {F : ℂ → E}
    (h : DiskBounds a F) (hs : ∀ x ∈ Ioo (0 : ℝ) 1, IsSelfAdjoint (F (x : ℂ)))
    {z : ℂ} (hz : ‖z‖ < 1) : F z = star (F (conj z)) := by
  let B := ball (0 : ℂ) 1
  let F' : ℂ → E := fun w => star (F (conj w))
  have hB : IsOpen B := isOpen_ball
  have hd : DifferentiableOn ℂ F B := h.holo.mono ball_subset_closedBall
  have hd' : DifferentiableOn ℂ F' B := by
    intro w hw
    have hw' : conj w ∈ B := by simpa [B, mem_ball] using hw
    have hwd := (hd.differentiableAt (hB.mem_nhds hw')).hasDerivAt
    exact (adjoint_reflection_deriv hwd).differentiableAt.differentiableWithinAt
  have hzero : (0 : ℂ) ∈ B := mem_ball_self one_pos
  have heq : EqOn F F' B := by
    apply (hd.analyticOnNhd hB).eqOn_of_preconnected_of_mem_closure
      (hd'.analyticOnNhd hB) (convex_ball (0 : ℂ) 1).isPreconnected hzero
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x := min ε 1 / 2
    have hx : 0 < x := by unfold x; positivity
    have hx1 : x < 1 := by unfold x; linarith [min_le_right ε (1 : ℝ)]
    have hxε : x < ε := by unfold x; linarith [min_le_left ε (1 : ℝ)]
    refine ⟨(x : ℂ), ⟨?_, ?_⟩, ?_⟩
    · change F (x : ℂ) = star (F (conj (x : ℂ)))
      rw [conj_ofReal, (hs x ⟨hx, hx1⟩).star_eq]
    · exact ofReal_ne_zero.mpr hx.ne'
    · rw [dist_zero_left, Complex.norm_of_nonneg hx.le]
      exact hxε
  exact heq (by simpa [B, mem_ball] using hz)

end Battery
