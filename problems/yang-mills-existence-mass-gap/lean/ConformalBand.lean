import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
The operator estimate used for the low-mass interval theorem in
"Dilatations below the spectral threshold of the stress trace".
Use the real Hilbert inner product on a common invariant domain of vectors
of energy at least e and invariant mass at most r. No completeness is used.
The relation Z = [C,S]/4 and the lower form bound on [Z,S]/2 are inputs.
S represents squared mass, and q(x) represents ‖√S x‖. The square root
need not act within the domain. The Wightman and localization arguments
constructing these data are outside this file.
-/

noncomputable section
namespace ConformalBand

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Data (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  S : E →ₗ[ℝ] E
  C : E →ₗ[ℝ] E
  Z : E →ₗ[ℝ] E
  q : E → ℝ
  r : ℝ
  e : ℝ
  hr : 0 ≤ r
  he : 0 < e
  hq : ∀ x, 0 ≤ q x
  positive : ∀ x, ⟪x, S x⟫ = q x ^ 2
  symmetricS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫
  symmetricC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫
  skewZ : ∀ x y, ⟪Z x, y⟫ = -⟪x, Z y⟫
  cap : ∀ x, ‖S x‖ ≤ r * q x
  first : ∀ x, C (S x) - S (C x) = (4 : ℝ) • Z x
  second : ∀ x, 2 * e * q x ^ 2 ≤ ⟪x, Z (S x) - S (Z x)⟫

namespace Data

variable (d : Data E)

theorem weighted (x : E) : d.q x ≤ d.r / d.e * ‖d.Z x‖ := by
  have hx := d.hq x
  have hr := d.hr
  have he := d.he
  have hs := d.second x
  rw [inner_sub_right, ← d.symmetricS, real_inner_comm (d.Z x) (d.S x)] at hs
  have hz := d.skewZ x (d.S x)
  have hi : -⟪d.Z x, d.S x⟫ ≤ ‖d.Z x‖ * (d.r * d.q x) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (d.cap x) (norm_nonneg _)))
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_right _ h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (le_div_iff₀ he).mpr
  linarith only [hs, hi, hz]

/-- Cauchy--Schwarz for the positive quadratic form of S. -/
theorem form_bound (x y : E) : ⟪x, d.S y⟫ ≤ d.q x * d.q y := by
  have hx := d.hq x
  have hy := d.hq y
  rcases hx.eq_or_lt with h | h
  · have hs : d.S x = 0 := by
      apply norm_le_zero_iff.mp
      simpa [← h] using d.cap x
    rw [← d.symmetricS, hs, inner_zero_left]
    positivity
  rcases hy.eq_or_lt with k | k
  · have hs : d.S y = 0 := by
      apply norm_le_zero_iff.mp
      simpa [← k] using d.cap y
    rw [hs, inner_zero_right]
    positivity
  have hp := d.positive (d.q y • x - d.q x • y)
  have hp' := sq_nonneg (d.q (d.q y • x - d.q x • y))
  rw [← hp] at hp'
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, d.positive] at hp'
  rw [← d.symmetricS y x, real_inner_comm x (d.S y)] at hp'
  apply le_of_mul_le_mul_left _ (mul_pos h k)
  linarith only [hp']

def factor : ℝ := d.r ^ 2 * max (1 / d.e ^ 2) (1 / d.e) / 4

theorem factor_nonneg : 0 ≤ d.factor := by
  have he := d.he
  unfold factor
  positivity

theorem step (x : E) :
    ‖d.Z x‖ ≤ d.factor * (‖d.Z (d.C (d.Z x))‖ + ‖d.Z (d.C x)‖) := by
  have he := d.he
  have hr := d.hr
  have h₁ := d.form_bound (d.C (d.Z x)) x
  have h₂ : -⟪d.Z x, d.S (d.C x)⟫ ≤ ‖d.Z x‖ * (d.r * d.q (d.C x)) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (d.cap _) (norm_nonneg _)))
  have h₃ := congrArg (fun z : E => ⟪d.Z x, z⟫) (d.first x)
  dsimp only at h₃
  rw [inner_sub_right, ← d.symmetricC, real_inner_smul_right, real_inner_self_eq_norm_sq] at h₃
  have h₄ := mul_le_mul (d.weighted (d.C (d.Z x))) (d.weighted x) (d.hq _)
    (show 0 ≤ d.r / d.e * ‖d.Z (d.C (d.Z x))‖ by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (d.weighted (d.C x)) hr) (norm_nonneg (d.Z x))
  have h₆ := mul_le_mul_of_nonneg_right
    (le_max_left (1 / d.e ^ 2) (1 / d.e))
    (show 0 ≤ d.r ^ 2 * ‖d.Z x‖ * ‖d.Z (d.C (d.Z x))‖ by positivity)
  have h₇ := mul_le_mul_of_nonneg_right
    (le_max_right (1 / d.e ^ 2) (1 / d.e))
    (show 0 ≤ d.r ^ 2 * ‖d.Z x‖ * ‖d.Z (d.C x)‖ by positivity)
  rw [show (d.r / d.e * ‖d.Z (d.C (d.Z x))‖) * (d.r / d.e * ‖d.Z x‖) =
    1 / d.e ^ 2 * (d.r ^ 2 * ‖d.Z x‖ * ‖d.Z (d.C (d.Z x))‖) by ring] at h₄
  rw [show ‖d.Z x‖ * (d.r * (d.r / d.e * ‖d.Z (d.C x)‖)) =
    1 / d.e * (d.r ^ 2 * ‖d.Z x‖ * ‖d.Z (d.C x)‖) by ring] at h₅
  rcases (norm_nonneg (d.Z x)).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg d.factor_nonneg (by positivity)
  apply le_of_mul_le_mul_left _ hz
  unfold factor
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇]

def sumWords : ℕ → E → ℝ
  | 0, x => ‖d.Z x‖
  | n + 1, x => sumWords n (d.C (d.Z x)) + sumWords n (d.C x)

theorem iterate (n : ℕ) (x : E) :
    ‖d.Z x‖ ≤ d.factor ^ n * d.sumWords n x := by
  induction n generalizing x with
  | zero => simp [sumWords]
  | succ n ih =>
      rw [sumWords, pow_succ', mul_assoc, mul_add (d.factor ^ n)]
      exact (d.step x).trans (mul_le_mul_of_nonneg_left
        (add_le_add (ih _) (ih _)) d.factor_nonneg)

theorem bound (n : ℕ) (x : E) :
    d.q x ≤ d.r / d.e * d.factor ^ n * d.sumWords n x := by
  have he := d.he
  have hr := d.hr
  rw [mul_assoc]
  exact (d.weighted x).trans (mul_le_mul_of_nonneg_left (d.iterate n x) (by positivity))

end Data
end ConformalBand

#print axioms ConformalBand.Data.weighted
#print axioms ConformalBand.Data.form_bound
#print axioms ConformalBand.Data.factor_nonneg
#print axioms ConformalBand.Data.step
#print axioms ConformalBand.Data.iterate
#print axioms ConformalBand.Data.bound

