import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Extending infinitesimal rotations without a rank hypothesis

The family of vectors can be linearly dependent. Project any input into its
span, write it as a linear combination, and apply the same coefficients to
the specified velocities. Skew symmetry forces the result to be linear and
to agree with every prescribed velocity.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Saari.Mechanics

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_skew_extension (r s : ι → E)
    (hs : ∀ i, s i ∈ Submodule.span ℝ (Set.range r))
    (hsk : ∀ i j, ⟪s i, r j⟫ + ⟪r i, s j⟫ = 0) :
    ∃ A : E →L[ℝ] E, (∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫) ∧ ∀ i, A (r i) = s i := by
  let K := Submodule.span ℝ (Set.range r)
  have hrepr (x : E) : ∃ a : ι → ℝ, ∑ i, a i • r i = (K.orthogonalProjection x : E) :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (K.orthogonalProjection x).property
  let a (x : E) := Classical.choose (hrepr x)
  have ha (x : E) : ∑ i, a x i • r i = (K.orthogonalProjection x : E) :=
    Classical.choose_spec (hrepr x)
  let B (x : E) := ∑ i, a x i • s i
  have hB (x : E) : B x ∈ K := K.sum_mem fun i _ => K.smul_mem _ (hs i)
  have hp (x y : E) (hy : y ∈ K) : ⟪x, y⟫ = ⟪(K.orthogonalProjection x : E), y⟫ := by
    apply sub_eq_zero.mp
    rw [← inner_sub_left]
    exact Submodule.orthogonalProjection_inner_eq_zero (K := K) x y hy
  have hc (x : E) (i : ι) : ⟪B x, r i⟫ = -⟪x, s i⟫ := by
    rw [hp x _ (hs i), ← ha x]
    unfold B
    rw [sum_inner, sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left,
      eq_neg_of_add_eq_zero_left (hsk j i), mul_neg]
  have hBsk (x y : E) : ⟪B x, y⟫ = -⟪x, B y⟫ := by
    rw [real_inner_comm y (B x), hp y _ (hB x), ← ha y, real_inner_comm (B x), inner_sum]
    change _ = -⟪x, ∑ i, a y i • s i⟫
    rw [inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, real_inner_smul_right, hc, mul_neg]
  let F : E →ₗ[ℝ] E :=
    { toFun := B
      map_add' := by
        intro x y
        apply ext_inner_right ℝ
        intro z
        rw [hBsk, inner_add_left, inner_add_left, hBsk, hBsk, neg_add]
      map_smul' := by
        intro c x
        apply ext_inner_right ℝ
        intro z
        change ⟪B (c • x), z⟫ = ⟪c • B x, z⟫
        rw [hBsk, real_inner_smul_left, real_inner_smul_left, hBsk, mul_neg] }
  refine ⟨F.toContinuousLinearMap, hBsk, fun i => ?_⟩
  apply ext_inner_left ℝ
  intro x
  change ⟪x, B (r i)⟫ = ⟪x, s i⟫
  linarith only [hc x i, hBsk x (r i)]

end Saari.Mechanics
