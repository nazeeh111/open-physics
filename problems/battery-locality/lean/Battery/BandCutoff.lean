import Battery.SignAverage
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Sharp norm bound from a spectral band

If every occupied block of C in the energy basis has energy difference at
most D, the commutator divided by D is a convex combination of matrices
U C V with both U and V unitary. This proof of the cutoff estimate uses
only finite sums. It includes endpoints and repeated eigenvalues.
-/

noncomputable section
open Finset
open scoped Classical

namespace Battery.Band

open Positive (spectralPoint spectralPoint_on commute_spectralPoint spectralPoint_selfAdjoint)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]

structure Levels (B : A) (L : Finset ℝ) : Prop where
  hermitian : IsSelfAdjoint B
  detects : ∀ X Y : A, (∀ t ∈ L, ∀ Z : A, B * Z = t • Z → X * Z = Y * Z) → X = Y

def diagonal (B : A) (L : Finset ℝ) (f : ℝ → ℝ) : A :=
  ∑ t ∈ L, f t • spectralPoint B L t

namespace Levels
variable {B : A} {L : Finset ℝ} (h : Levels B L)
include h

theorem resolve : (∑ t ∈ L, spectralPoint B L t) = 1 := by
  refine h.detects _ _ fun s hs Z hz => ?_
  rw [sum_mul, one_mul]
  simp_rw [spectralPoint_on hs hz]
  rw [sum_ite_eq', if_pos hs]

theorem blocks {X Y : A} (he : ∀ x ∈ L, ∀ y ∈ L, spectralPoint B L x * X * spectralPoint B L y =
    spectralPoint B L x * Y * spectralPoint B L y) : X = Y := by
  have hh := sum_congr (s₁ := L) rfl fun x hx => sum_congr (s₁ := L) rfl fun y hy => he x hx y hy
  simp only [← mul_sum, h.resolve, mul_one, ← sum_mul, one_mul] at hh
  exact hh

theorem left (t : ℝ) : B * spectralPoint B L t = t • spectralPoint B L t := by
  refine h.detects _ _ fun s hs Z hz => ?_
  rw [mul_assoc, smul_mul_assoc, spectralPoint_on hs hz]
  split
  · rename_i ht
    rwa [ht]
  · rw [mul_zero, smul_zero]

theorem right (t : ℝ) : spectralPoint B L t * B = t • spectralPoint B L t :=
  (commute_spectralPoint (Commute.refl B) L t).eq.symm.trans (h.left t)

theorem diag_left (f : ℝ → ℝ) {s : ℝ} (hs : s ∈ L) :
    diagonal B L f * spectralPoint B L s = f s • spectralPoint B L s := by
  rw [diagonal, sum_mul, sum_eq_single_of_mem s hs]
  · rw [smul_mul_assoc, spectralPoint_on hs (h.left s), if_pos rfl]
  · intro t _ ht
    rw [smul_mul_assoc, spectralPoint_on hs (h.left s), if_neg ht, smul_zero]

variable [StarModule ℝ A]

theorem diag_sa (f : ℝ → ℝ) : IsSelfAdjoint (diagonal B L f) := by
  rw [isSelfAdjoint_iff, diagonal, star_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [star_smul, star_trivial, (spectralPoint_selfAdjoint h.hermitian L s).star_eq]

theorem diag_right (f : ℝ → ℝ) {s : ℝ} (hs : s ∈ L) :
    spectralPoint B L s * diagonal B L f = f s • spectralPoint B L s := by
  have e := congrArg star (h.diag_left f hs)
  rwa [star_mul, (h.diag_sa f).star_eq, star_smul, star_trivial (f s),
    (spectralPoint_selfAdjoint h.hermitian L s).star_eq] at e

theorem diag_unitary (f : ℝ → ℝ) (hf : ∀ t, f t * f t = 1) :
    diagonal B L f ∈ unitary A := by
  have he : diagonal B L f * diagonal B L f = 1 := by
    refine h.detects _ _ fun s hs Z hz => ?_
    have hz' : diagonal B L f * Z = f s • Z := by
      rw [diagonal, sum_mul, sum_eq_single_of_mem s hs]
      · rw [smul_mul_assoc, spectralPoint_on hs hz, if_pos rfl]
      · intro t _ ht
        rw [smul_mul_assoc, spectralPoint_on hs hz, if_neg ht, smul_zero]
    rw [mul_assoc, hz', mul_smul_comm, hz', smul_smul, hf, one_smul, one_mul]
  rw [unitary.mem_iff, (h.diag_sa f).star_eq]
  exact ⟨he, he⟩

omit [StarModule ℝ A] in
theorem difference (C : A) (x y : ℝ) :
    spectralPoint B L x * (B * C - C * B) * spectralPoint B L y =
      (x - y) • (spectralPoint B L x * C * spectralPoint B L y) := by
  rw [mul_sub, sub_mul, ← mul_assoc _ B C, h.right, smul_mul_assoc, smul_mul_assoc,
    ← mul_assoc _ C B, mul_assoc _ B _, h.left, mul_smul_comm, sub_smul]

omit [StarModule ℝ A] in
/-- If B differs by at most D/2 from an operator commuting with X, and the
difference commutes with B, then X has bandwidth at most D. -/
theorem cutoff {K X : A} {D : ℝ} (hk : 2 * ‖K‖ ≤ D)
    (hb : Commute K B) (hx : Commute (B - K) X) {x y : ℝ} (hd : D < |x - y|) :
    spectralPoint B L x * X * spectralPoint B L y = 0 := by
  let Z := spectralPoint B L x * X * spectralPoint B L y
  have hc : Commute (B - K) B := (Commute.refl B).sub_left hb
  have hz : Commute (B - K) Z :=
    ((commute_spectralPoint hc L x).mul_right hx).mul_right (commute_spectralPoint hc L y)
  have h₁ : B * Z = x • Z := by
    unfold Z
    rw [← mul_assoc, ← mul_assoc, h.left, smul_mul_assoc, smul_mul_assoc]
  have h₂ : Z * B = y • Z := by
    unfold Z
    rw [mul_assoc, h.right, mul_smul_comm]
  have he : (x - y) • Z = K * Z - Z * K := by
    have hu := hz.eq
    rw [sub_mul, mul_sub, h₁, h₂] at hu
    rw [sub_smul]
    calc
      _ = (x • Z - K * Z) + (K * Z - y • Z) := by abel
      _ = _ := by rw [hu]; abel
  apply Classical.byContradiction
  intro hne
  have hp : 0 < ‖Z‖ := norm_pos_iff.mpr hne
  have hn : ‖(x - y) • Z‖ ≤ 2 * ‖K‖ * ‖Z‖ := by
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le K Z) (norm_mul_le Z K)).trans_eq
      (by ring))
  rw [norm_smul, Real.norm_eq_abs] at hn
  exact (not_le.mpr (hk.trans_lt hd)) (le_of_mul_le_mul_right hn hp)

theorem sandwich (C : A) (f g : ℝ → ℝ) {x y : ℝ} (hx : x ∈ L) (hy : y ∈ L) :
    spectralPoint B L x * (diagonal B L f * C * diagonal B L g) * spectralPoint B L y =
      (f x * g y) • (spectralPoint B L x * C * spectralPoint B L y) := by
  rw [← mul_assoc, ← mul_assoc, h.diag_right f hx, mul_assoc _ (diagonal B L g),
    h.diag_left g hy, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]

variable [CStarRing A]

/-- The operator norm of the entire sum C appears on the right. -/
theorem norm_bound (C : A) {D : ℝ} (hD : 0 < D)
    (hb : ∀ x ∈ L, ∀ y ∈ L, D < |x-y| →
      spectralPoint B L x * C * spectralPoint B L y = 0) :
    ‖B * C - C * B‖ ≤ D * ‖C‖ := by
  obtain ⟨T, w, u, v, hw, hs, hu, hv, he⟩ := interpolate L hD
  let Z := fun t => diagonal B L (u t) * C * diagonal B L (v t)
  have hn : ∀ t, ‖Z t‖ = ‖C‖ := by
    intro t
    unfold Z
    rw [CStarRing.norm_mul_mem_unitary _ (h.diag_unitary _ (hv t)),
      CStarRing.norm_mem_unitary_mul _ (h.diag_unitary _ (hu t))]
  have hi : B * C - C * B = D • ∑ t ∈ T, w t • Z t := by
    refine h.blocks fun x hx y hy => ?_
    rw [h.difference, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
    simp_rw [mul_smul_comm, smul_mul_assoc, Z, h.sandwich C _ _ hx hy, smul_smul]
    rw [← sum_smul, smul_smul]
    rcases le_or_gt |x-y| D with hd | hd
    · rw [he x hx y hy hd, mul_div_cancel₀ _ hD.ne']
    · rw [hb x hx y hy hd, smul_zero, smul_zero]
  rw [hi, norm_smul, Real.norm_eq_abs, abs_of_pos hD]
  apply mul_le_mul_of_nonneg_left _ hD.le
  calc
    _ ≤ ∑ t ∈ T, ‖w t • Z t‖ := norm_sum_le _ _
    _ = ∑ t ∈ T, w t * ‖C‖ := by
      refine sum_congr rfl fun t ht => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw t ht), hn]
    _ = ‖C‖ := by rw [← sum_mul, hs, one_mul]

end Levels
end Battery.Band
