import Mathlib.Analysis.Complex.Schwarz

/-!
# A contractive replacement for the positive moments of a complex variable

For a single label the linear combination of evaluations at 1 and 0 sends
every positive power of its variable to the same multiplier. Its norm on
a disk of radius `1 + 2 * ‖m - 1‖` is at most one, by the Schwarz lemma.
-/

open scoped ComplexConjugate
open Metric Set

namespace Battery.Moment

noncomputable section

/-- Radius for a label with multiplier `m`. -/
def radius (m : ℂ) : ℝ := 1 + 2 * ‖m - 1‖

theorem one_le_radius (m : ℂ) : 1 ≤ radius m := by
  unfold radius
  exact le_add_of_nonneg_right (by positivity)

private theorem disk_automorphism {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖v - u‖ < ‖1 - conj u * v‖ := by
  have hsq : ‖1 - conj u * v‖ ^ 2 - ‖v - u‖ ^ 2 = (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have h : 0 < (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg u, norm_nonneg v]
  rw [← hsq] at h
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_pos.mp h)

private theorem schwarz_pick {r : ℝ} (hr : 1 < r) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 r))
    (hf : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ < 1) :
    r * ‖f 1 - f 0‖ ≤ ‖1 - conj (f 0) * f 1‖ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by simpa using hr)
  have h0 := hf 0 (mem_ball_self hr0)
  have hden : ∀ z ∈ ball (0 : ℂ) r, 0 < ‖1 - conj (f 0) * f z‖ :=
    fun z hz => (norm_nonneg _).trans_lt (disk_automorphism h0 (hf z hz))
  let g : ℂ → ℂ := fun z => (f z - f 0) / (1 - conj (f 0) * f z)
  have hg : DifferentiableOn ℂ g (ball 0 r) :=
    (hd.sub (differentiableOn_const _)).div
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul hd))
      (fun z hz => norm_pos_iff.mp (hden z hz))
  have hg0 : g 0 = 0 := by simp [g]
  have hmap : MapsTo g (ball 0 r) (ball (g 0) 1) := by
    rw [hg0]
    intro z hz
    rw [mem_ball_zero_iff]
    dsimp [g]
    rw [norm_div, div_lt_one (hden z hz)]
    exact disk_automorphism h0 (hf z hz)
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hmap h1
  rw [hg0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hs
  dsimp [g] at hs
  rw [norm_div, div_le_div_iff₀ (hden 1 h1) hr0, one_mul, mul_comm] at hs
  exact hs

private theorem den_bound {u v : ℂ} (hv : ‖v‖ < 1) :
    ‖1 - conj u * v‖ ≤ 2 * (1 - ‖v‖) + ‖v - u‖ := by
  have h1 : ‖1 - conj v * v‖ = 1 - ‖v‖ ^ 2 := by
    rw [mul_comm (conj v), Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by nlinarith [norm_nonneg v])
  calc
    ‖1 - conj u * v‖ = ‖(1 - conj v * v) + conj (v - u) * v‖ := by
      rw [map_sub]
      congr 1
      ring
    _ ≤ ‖1 - conj v * v‖ + ‖conj (v - u) * v‖ := norm_add_le _ _
    _ ≤ 2 * (1 - ‖v‖) + ‖v - u‖ := by
      rw [h1, norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (1 - ‖v‖), mul_nonneg (norm_nonneg (v - u)) (sub_nonneg.mpr hv.le)]


private theorem eval_strict {m : ℂ} (hm : m ≠ 1) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 (radius m)))
    (hf : ∀ z ∈ ball (0 : ℂ) (radius m), ‖f z‖ < 1) :
    ‖m * f 1 + (1 - m) * f 0‖ ≤ 1 := by
  have hr : 1 < radius m := by
    have hm' := norm_sub_pos_iff.mpr hm
    unfold radius
    linarith
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (radius m) := mem_ball_zero_iff.mpr (by simpa using hr)
  have h := (schwarz_pick hr hd hf).trans (den_bound (hf 1 h1))
  calc
    ‖m * f 1 + (1 - m) * f 0‖ = ‖f 1 + (m - 1) * (f 1 - f 0)‖ := by congr 1; ring
    _ ≤ ‖f 1‖ + ‖(m - 1) * (f 1 - f 0)‖ := norm_add_le _ _
    _ ≤ 1 := by
      rw [norm_mul]
      unfold radius at h
      linarith

/-- Scalar version, allowing a closed disk and equality in the norm bound. -/
theorem eval_scalar {m : ℂ} {K : ℝ} {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 (radius m)))
    (hf : ∀ z : ℂ, ‖z‖ ≤ radius m → ‖f z‖ ≤ K) :
    ‖m * f 1 + (1 - m) * f 0‖ ≤ K := by
  rcases eq_or_ne m 1 with rfl | hm
  · simpa using hf 1 (by simpa using one_le_radius 1)
  by_contra! h
  obtain ⟨D, hD, hDf⟩ := exists_between h
  have hK : 0 ≤ K := (norm_nonneg _).trans (hf 1 (by simpa using one_le_radius m))
  have hD' := hK.trans_lt hD
  let g : ℂ → ℂ := fun z => f z / (D : ℂ)
  have hg : DifferentiableOn ℂ g (ball 0 (radius m)) := hd.div_const _
  have hgd : ∀ z ∈ ball (0 : ℂ) (radius m), ‖g z‖ < 1 := by
    intro z hz
    dsimp [g]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD', div_lt_one hD']
    exact (hf z (mem_ball_zero_iff.mp hz).le).trans_lt hD
  have hb := eval_strict hm hg hgd
  dsimp [g] at hb
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hD', div_le_one hD'] at hb
  exact hDf.not_le hb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The moment replacement is contractive for functions valued in any complex
normed space, including operators in operator norm. -/
theorem eval {m : ℂ} {K : ℝ} {f : ℂ → E}
    (hd : DifferentiableOn ℂ f (ball 0 (radius m)))
    (hf : ∀ z : ℂ, ‖z‖ ≤ radius m → ‖f z‖ ≤ K) :
    ‖m • f 1 + (1 - m) • f 0‖ ≤ K := by
  rcases eq_or_ne (m • f 1 + (1 - m) • f 0) 0 with h | h
  · rw [h, norm_zero]
    exact (norm_nonneg _).trans (hf 1 (by simpa using one_le_radius m))
  obtain ⟨L, hL, hLx⟩ := exists_dual_vector ℂ _ h
  have hb : ∀ z : ℂ, ‖z‖ ≤ radius m → ‖(L ∘ f) z‖ ≤ K := by
    intro z hz
    exact (L.le_of_opNorm_le hL.le (f z)).trans (by simpa using hf z hz)
  have hs := eval_scalar (L.differentiable.comp_differentiableOn hd) hb
  calc
    ‖m • f 1 + (1 - m) • f 0‖ = ‖L (m • f 1 + (1 - m) • f 0)‖ := by
      rw [hLx, RCLike.norm_ofReal, abs_norm]
    _ ≤ K := by simpa only [map_add, map_smul, smul_eq_mul, Function.comp_apply] using hs

end
end Battery.Moment
