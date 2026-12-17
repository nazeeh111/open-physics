import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite ingredients of the boundary translation rank estimates.
The main result here is a lower bound against an arbitrary sum of
fewer than N complex products, assuming a coercive quadratic form.
The estimates producing coercivity from a spectral measure, analytic
limits, and identification of physical fields are outside this file.
-/

namespace BoundaryRanks
open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem null_coefficient (v : Matrix κ ι ℂ)
    (hk : Fintype.card κ < Fintype.card ι) :
    ∃ x : ι → ℂ, x ≠ 0 ∧ v.mulVec x = 0 := by
  by_contra h
  have hinj : Function.Injective v.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro x hx
    by_contra nx
    exact h ⟨x,nx,hx⟩
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi] at hd
  exact (not_le_of_gt hk) hd

theorem sum_norm_squared (x : ι → ℂ) :
    (∑ i, ‖x i‖)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖x i‖^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun _ => (1:ℝ)) (fun i => ‖x i‖)

theorem positive_sum_norm (x : ι → ℂ) (hx : x ≠ 0) :
    0 < ∑ i, ‖x i‖^2 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    exact hx (funext fun i => by
      by_contra e
      exact h ⟨i,e⟩)
  exact sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ i, sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr hi)⟩

theorem entry_error (A : Matrix ι ι ℂ) (x : ι → ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (herr : ∀ i j, ‖A i j‖ ≤ δ) :
    ‖∑ i, star (x i) * A.mulVec x i‖ ≤
      (δ * (Fintype.card ι : ℝ)) * ∑ i, ‖x i‖^2 := by
  have hb (i : ι) : ‖A.mulVec x i‖ ≤ δ * ∑ j, ‖x j‖ := by
    rw [mul_sum]
    change ‖∑ j, A i j * x j‖ ≤ _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (herr i j) (norm_nonneg _)
  calc
    _ ≤ ∑ i, ‖star (x i) * A.mulVec x i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖x i‖ * (δ * ∑ j, ‖x j‖) := by
        apply sum_le_sum
        intro i _
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
    _ = δ * (∑ i, ‖x i‖)^2 := by rw [← sum_mul]; ring
    _ ≤ δ * ((Fintype.card ι:ℝ) * ∑ i, ‖x i‖^2) :=
        mul_le_mul_of_nonneg_left (sum_norm_squared x) hδ
    _ = _ := by ring

/-- Rank obstruction in the uniform entry norm. No symmetry or
    positivity is needed for the approximant u * v. -/
theorem rank_obstruction (G : Matrix ι ι ℂ) (u : Matrix ι κ ℂ)
    (v : Matrix κ ι ℂ) (hk : Fintype.card κ < Fintype.card ι)
    (σ δ : ℝ) (hδ : 0 ≤ δ)
    (coercive : ∀ x : ι → ℂ, σ * (∑ i, ‖x i‖^2) ≤
      ‖∑ i, star (x i) * G.mulVec x i‖)
    (herr : ∀ i j, ‖G i j - (u * v) i j‖ ≤ δ) :
    σ ≤ δ * (Fintype.card ι:ℝ) := by
  obtain ⟨x,hx,hv⟩ := null_coefficient v hk
  have he := entry_error (G - u * v) x δ hδ herr
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero, sub_zero] at he
  exact le_of_mul_le_mul_right ((coercive x).trans he) (positive_sum_norm x hx)

theorem simplex_rows (n : ℕ) :
    ∑ i ∈ range n, (i+2).choose 2 = (n+2).choose 3 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.sum_range_add_choose n 2]

theorem scaled_degree (n : ℕ) :
    6 * (n+2).choose 3 = n * (n+1) * (n+2) := by
  have h₁ := Nat.succ_mul_choose_eq (n+1) 2
  have h₂ := Nat.succ_mul_choose_eq n 1
  rw [Nat.choose_one_right] at h₂
  change (n+2) * Nat.choose (n+1) 2 = Nat.choose (n+2) 3 * 3 at h₁
  change (n+1) * n = Nat.choose (n+1) 2 * 2 at h₂
  calc
    _ = 2 * ((n+2).choose 3 * 3) := by ring
    _ = (n+2) * ((n+1).choose 2 * 2) := by rw [← h₁]; ring
    _ = _ := by rw [← h₂]; ring

theorem shell_index (n k : ℕ) (hn : 1 ≤ n)
    (hlo : (n+1).choose 3 ≤ k) (hhi : k < (n+2).choose 3) :
    (n-1)^3 ≤ 6*k ∧ 6*k < (n+2)^3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h₁ := Nat.mul_le_mul_left 6 hlo
  have h₂ := Nat.mul_lt_mul_of_pos_left hhi (by decide : 0 < 6)
  rw [show 1+m+1 = m+2 by omega, scaled_degree] at h₁
  rw [scaled_degree] at h₂
  rw [show 1+m-1 = m by omega]
  constructor
  · exact le_trans (by nlinarith) h₁
  · exact lt_of_lt_of_le h₂ (by nlinarith)

theorem frequency_budget (a g m : ℝ) (h : g ≤ m + 2*a)
    (hs : 2*a < g) : 0 < m := by linarith

theorem positive_mass_squared (b g E : ℝ) (hb : 0 ≤ b) (hg : 0 < g)
    (he : b+g ≤ E) : g^2 + 2*b*g ≤ E^2-b^2 := by
  have hp : 0 ≤ b+g := by linarith
  nlinarith [mul_self_le_mul_self hp he]

theorem rank_count_threshold (a g : ℝ)
    (h : 8*a^3 < g^3) : 2*a < g := by
  by_contra H
  have ht : g ≤ 2*a := le_of_not_gt H
  nlinarith [mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ (2*a)^2 + 2*a*g + g^2 by nlinarith [sq_nonneg (a+g)])]

theorem angular_gram_difference (a b z : ℝ)
    (h : 2*z ≤ a+b) : (a+b)-2*z ≥ 0 := by linarith

theorem lower_projection (g e r δ x : ℝ)
    (hu : 0 ≤ g-e)
    (hg : g ≤ r*δ+x) (hx : x ≤ e) :
    g-e ≤ r*δ ∧ 0 ≤ r*δ := by
  constructor <;> linarith

/-- A physical subspace lower bound survives an orthogonal extra Gram
    kernel. The tests may depend on the resolution. -/
theorem projected_rank (G P : Matrix ι ι ℂ) (u : Matrix ι κ ℂ)
    (v : Matrix κ ι ℂ) (hk : Fintype.card κ < Fintype.card ι)
    (σ δ : ℝ) (hδ : 0 ≤ δ)
    (coercive : ∀ x : ι → ℂ, σ * (∑ i, ‖x i‖^2) ≤
      (∑ i, star (x i) * P.mulVec x i).re)
    (extra : ∀ x : ι → ℂ, 0 ≤
      (∑ i, star (x i) * (G - P).mulVec x i).re)
    (herr : ∀ i j, ‖G i j - (u * v) i j‖ ≤ δ) :
    σ ≤ δ * (Fintype.card ι:ℝ) := by
  apply rank_obstruction G u v hk σ δ hδ _ herr
  intro x
  have hx := extra x
  simp only [Matrix.sub_mulVec, Pi.sub_apply, mul_sub, sum_sub_distrib,
    Complex.sub_re, sub_nonneg] at hx
  exact ((coercive x).trans hx).trans (Complex.re_le_norm _)

/-- On uniformly chosen indices, the sign contrast recovers a
    normalized covariance. -/
theorem sign_contrast (r a b : ℝ) :
    ((r * (1+a) * (1+b) / 4 - r * (1+a) * (1-b) / 4) -
      (r * (1-a) * (1+b) / 4 - r * (1-a) * (1-b) / 4)) =
    r*a*b := by ring

/-- One direction of stability of the positive density set under
    small total variation perturbations, in pointwise form. -/
theorem density_loss (c x y : ℝ) (hx : c ≤ x) (hy : y < c/2) :
    c/2 < |x-y| := by
  exact lt_of_lt_of_le (by linarith : c/2 < x-y) (le_abs_self _)

theorem rank_charge (σ d N : ℝ) (hN : 0 < N)
    (h : σ ≤ d * N^2 * N) : σ / N^3 ≤ d := by
  rw [div_le_iff₀ (by positivity : 0 < N^3)]
  exact h.trans_eq (by ring)

#print axioms null_coefficient
#print axioms sum_norm_squared
#print axioms positive_sum_norm
#print axioms entry_error
#print axioms rank_obstruction
#print axioms simplex_rows
#print axioms scaled_degree
#print axioms shell_index
#print axioms frequency_budget
#print axioms positive_mass_squared
#print axioms rank_count_threshold
#print axioms angular_gram_difference
#print axioms lower_projection
#print axioms projected_rank
#print axioms sign_contrast
#print axioms density_loss
#print axioms rank_charge

end BoundaryRanks
