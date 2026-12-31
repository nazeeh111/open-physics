import Saari.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# An odd-dimensional matrix pencil

The free motion of some real contrast vanishes within one signed quarter
period. This is the real-eigenvector step, written without matrix inverses.
-/
noncomputable section
open Finset Set Matrix Real
namespace Saari.Shell

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private lemma odd_pencil (A B : Mat) :
    ∃ t ∈ Icc (-(π/2)) (π/2), (cos t • A + sin t • B).det = 0 := by
  let f (t : ℝ) := (cos t • A + sin t • B).det
  have hf : Continuous f := (continuous_cos.smul (continuous_const (y := A)) |>.add
    (continuous_sin.smul (continuous_const (y := B)))).matrix_det
  have h₁ : f (-(π/2)) = -B.det := by
    norm_num [f, cos_neg, sin_neg, Matrix.det_neg]
  have h₂ : f (π/2) = B.det := by simp [f]
  have hπ : -(π/2) ≤ π/2 := by linarith [Real.pi_pos]
  have hi : (0:ℝ) ∈ f '' Icc (-(π/2)) (π/2) := by
    rcases le_total (0:ℝ) B.det with hp | hn
    · apply intermediate_value_Icc hπ hf.continuousOn
      rw [h₁, h₂]
      exact ⟨neg_nonpos.mpr hp, hp⟩
    · apply intermediate_value_Icc' hπ hf.continuousOn
      rw [h₁, h₂]
      exact ⟨hn, neg_nonneg.mpr hn⟩
  exact hi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def columns (e : E ≃ₗ[ℝ] (Fin 3 → ℝ)) (x : Fin 4 → E) : Mat :=
  Matrix.of fun i j => e (x j.succ - x 0) i

private lemma balanced_kernel (e : E ≃ₗ[ℝ] (Fin 3 → ℝ)) (x : Fin 4 → E)
    (hx : (columns e x).det = 0) : ∃ c, Balanced c ∧ combine c x = 0 := by
  obtain ⟨d, hd, hdx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hx
  let b : Fin 4 → ℝ := Fin.cons (-(∑ i, d i)) d
  have hb : (∑ i, b i) = 0 := by simp [b, Fin.sum_univ_succ (n := 3)]
  have hd' : (∑ i, d i • (x i.succ - x 0)) = 0 := by
    apply e.injective
    ext j
    rw [map_sum, map_zero, Finset.sum_apply]
    have h := congrFun hdx j
    simp only [Matrix.mulVec, dotProduct, columns, Matrix.of_apply, Pi.zero_apply] at h
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [mul_comm] using h
  have hb' : combine b x = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul] at hd'
    rw [combine, Fin.sum_univ_succ]
    simp only [b, Fin.cons_zero, Fin.cons_succ, neg_smul]
    rw [add_comm, ← sub_eq_add_neg]
    exact hd'
  have hℓ : 0 < ∑ i, |b i| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
    have hne : b j.succ ≠ 0 := by simpa [b] using hj
    exact sum_pos' (fun i _ => abs_nonneg _) ⟨j.succ, mem_univ _, abs_pos.mpr hne⟩
  let t := 2 / (∑ i, |b i|)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨fun i => t * b i, ⟨?_, ?_⟩, ?_⟩
  · rw [← mul_sum, hb, mul_zero]
  · simp only [abs_mul, abs_of_pos ht, ← mul_sum, t, div_mul_cancel₀ _ hℓ.ne']
  · simp only [combine, MulAction.mul_smul, ← smul_sum] at hb' ⊢
    rw [hb', smul_zero]

lemma combine_pencil (x v : Fin 4 → E) (a b : ℝ) (c : Fin 4 → ℝ) :
    combine c (fun i => a • x i + b • v i) = a • combine c x + b • combine c v := by
  simp only [combine, smul_add, sum_add_distrib, smul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => smul_comm _ _ _
  · exact sum_congr rfl fun i _ => smul_comm _ _ _

/-- Take the eigenline and the time direction in a single determinant test. -/
theorem quarter_zero [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (x v : Fin 4 → E) :
    ∃ c, Balanced c ∧ ∃ s T : ℝ, s ^ 2 = 1 ∧ 0 ≤ T ∧ T ≤ π/2 ∧
      cos T • combine c x + sin T • s • combine c v = 0 := by
  let e : E ≃ₗ[ℝ] (Fin 3 → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [hdim])
  obtain ⟨t, ht, hzero⟩ := odd_pencil (columns e x) (columns e v)
  have hcol : columns e (fun i => cos t • x i + sin t • v i) =
      cos t • columns e x + sin t • columns e v := by
    ext i j
    simp only [columns, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, map_sub,
      map_add, map_smul, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [← hcol] at hzero
  obtain ⟨c, hc, hz⟩ := balanced_kernel e _ hzero
  rw [combine_pencil] at hz
  refine ⟨c, hc, ?_⟩
  rcases le_total 0 t with ht' | ht'
  · exact ⟨1, t, one_pow _, ht', ht.2, by simpa using hz⟩
  · refine ⟨-1, -t, by norm_num, neg_nonneg.mpr ht', by linarith [ht.1], ?_⟩
    simpa [cos_neg, sin_neg] using hz

end Saari.Shell
