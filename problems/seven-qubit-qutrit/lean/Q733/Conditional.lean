import Q733.Physical
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Five-site parity. The hypotheses use the overlaps of two even sign strings,
which are 5 on the diagonal and 1 or -3 off it. The quadratic reproducing
kernel recovers each four-by-three coefficient block from low-weight data. -/
namespace Q733.Conditional
noncomputable section
open Finset
open scoped Matrix
set_option maxHeartbeats 600000
variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev Block := Matrix (Fin 4) (Fin 3) ℂ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

omit [Fintype α] in
theorem kernel (z : ℂ) (s t : α)
    (hit : s = t → z = 5) (miss : s ≠ t → z = 1 ∨ z = -3) :
    z*z + 2*z - 3 = if t = s then (32:ℂ) else 0 := by
  by_cases h : s = t
  · rw [hit h, if_pos h.symm]
    norm_num
  · rw [if_neg (Ne.symm h)]
    rcases miss h with e | e <;> rw [e] <;> norm_num

theorem block_isometry (A : α → Block) (c : α → Fin 5 → ℂ)
    (diag : ∀ s, ∑ i, c s i * c s i = 5)
    (off : ∀ s t, s ≠ t →
      (∑ i, c s i * c t i) = 1 ∨ (∑ i, c s i * c t i) = -3)
    (unit : ∑ s, (A s)ᴴ * A s = 1)
    (r : Fin 5 → ℂ) (q : Fin 5 → Fin 5 → ℂ)
    (first : ∀ i, ∑ t, c t i • ((A t)ᴴ * A t) = r i • (1:Mat))
    (second : ∀ i j, ∑ t, (c t i*c t j) • ((A t)ᴴ * A t) = q i j • (1:Mat))
    (s : α) : ∃ p : ℂ, (A s)ᴴ * A s = p • (1:Mat) := by
  let d := fun t => ∑ i, c s i * c t i
  let M := fun t => (A t)ᴴ * A t
  let a := ∑ i, c s i * r i
  let b := ∑ i, ∑ j, (c s i * c s j) * q i j
  have h₁ : ∑ t, d t • M t = a • (1:Mat) := by
    simp only [d, a, M, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [mul_smul, ← Finset.smul_sum, first]
  have h₂ : ∑ t, (d t * d t) • M t = b • (1:Mat) := by
    have e (t : α) : d t * d t =
        ∑ i, ∑ j, (c s i * c s j) * (c t i * c t j) := by
      simp only [d, Finset.sum_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    simp only [e, b, M, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    have qij := second i j
    simp only [mul_smul] at qij
    simp only [mul_smul, ← Finset.smul_sum, qij]
  have H : ∑ t, (d t*d t + 2*d t - 3) • M t = (32:ℂ) • M s := by
    have step (t : α) := kernel (d t) s t
      (fun h => by subst t; exact diag s) (off s t)
    simp only [step, ite_smul, zero_smul, Finset.sum_ite_eq', mem_univ, if_true]
  have e : (32:ℂ) • M s = (b + 2*a - 3) • (1:Mat) := by
    rw [← H]
    simp only [sub_smul, add_smul, mul_smul (2:ℂ), sum_sub_distrib,
      sum_add_distrib, ← Finset.smul_sum, h₁, h₂]
    have h : ∑ t, M t = 1 := unit
    rw [h]
  use ((32:ℂ)⁻¹ * (b + 2*a - 3))
  change M s = _
  rw [mul_smul, ← e, inv_smul_smul₀ (by norm_num : (32:ℂ) ≠ 0)]

theorem complement (A : Block) (p : ℂ) (iso : Aᴴ * A = p • (1:Mat)) :
    let R := p • (1 : Matrix (Fin 4) (Fin 4) ℂ) - A * Aᴴ
    R * A = 0 ∧ R * R = p • R ∧ R.trace = p := by
  intro R
  have left : R * A = 0 := by
    dsimp [R]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
      iso, Matrix.mul_smul, Matrix.mul_one, sub_self]
  refine ⟨left, ?_, ?_⟩
  · change R * (p • (1 : Matrix (Fin 4) (Fin 4) ℂ) - A * Aᴴ) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
      left, Matrix.zero_mul, sub_zero]
  · dsimp [R]
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, iso, Matrix.trace_smul, Matrix.trace_smul]
    norm_num [Matrix.trace_one, smul_eq_mul]
    ring

omit [Fintype α] [DecidableEq α] in
theorem support (S : Finset α) (p : α → ℝ) (q₁ q₂ : ℝ)
    (first : ∑ s ∈ S, p s = 1) (nn : 0 ≤ q₁)
    (parseval : 16 * ∑ s ∈ S, p s ^ 2 = 1 + q₁ + q₂)
    (budget : 5*q₁ + 4*q₂ ≤ 1) : 13 ≤ S.card := by
  have e : 0 ≤ ∑ s ∈ S, (13*p s - 1)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have f : ∑ s ∈ S, (13*p s - 1)^2 =
      169 * ∑ s ∈ S, p s ^ 2 - 26 * ∑ s ∈ S, p s + S.card := by
    have e₀ (s : α) : (13*p s - 1)^2 = 169*p s^2 - 26*p s + 1 := by ring
    simp only [e₀, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul, mul_one]
  have gt : (12:ℝ) < (S.card:ℝ) := by linarith only [e,f,first,nn,parseval,budget]
  exact Nat.succ_le_of_lt (by exact_mod_cast gt : 12 < S.card)

end
end Q733.Conditional
