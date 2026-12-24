import CQC.CoverSimultaneous

/-! The elementary part of the anticommutation argument. No
invertibility assumption is made on the common matrix. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix Finset
open scoped Matrix ComplexOrder

structure Obstruction (T C E : Mat B) : Prop where
  first : Commute T C
  second : Commute T E
  anti : T * (C * E + E * C) = 0
  nonzeroC : T * C ≠ 0
  nonzeroE : T * E ≠ 0

variable {T C E : Mat B}

theorem switch_order (h : Obstruction T C E) : Obstruction T E C :=
  ⟨h.second,h.first,by rw [add_comm]; exact h.anti,h.nonzeroE,h.nonzeroC⟩

theorem not_constant (h : Obstruction T C E) (z : ℂ) : T * C ≠ z • T := by
  intro eq
  have hn : z ≠ 0 := by
    intro h0
    exact h.nonzeroC (by rw [eq,h0,zero_smul])
  have e := h.anti
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    eq, h.second.eq, Matrix.mul_assoc, eq, Matrix.smul_mul, Matrix.mul_smul,
    h.second.eq, ← two_smul ℂ, smul_smul] at e
  exact (smul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hn)
    (ne_of_eq_of_ne h.second.eq.symm h.nonzeroE)) e

theorem not_scalar (h : Obstruction T C E) (z : ℂ) : C ≠ z • (1 : Mat B) := by
  intro eq
  exact not_constant h z (by rw [eq, Matrix.mul_smul, Matrix.mul_one])

theorem repeated_score (c : B → ℝ) :
    ∃ a, ∀ i, c i ≠ a → ∀ j, j ≠ i → c j ≠ c i := by
  by_cases h : c 1 = c 2
  · refine ⟨c 1,?_⟩
    intro i e j d
    fin_cases i <;> fin_cases j <;> simp_all [ne_comm]
  · refine ⟨c 0,?_⟩
    intro i e j d
    fin_cases i <;> fin_cases j <;> simp_all [ne_comm]

theorem entries_distinct {c : B → ℝ} (h : Commute T (diagR c)) (i j : B)
    (e : c i ≠ c j) : T i j = 0 := by
  have a := congrArg (fun X : Mat B => X i j) h.eq
  simp only [diagR,mul_diagonal,diagonal_mul] at a
  by_contra hv
  rw [mul_comm (T i j)] at a
  exact e (Complex.ofReal_injective (mul_right_cancel₀ hv a.symm))

theorem surviving_row {c : B → ℝ} (h : Obstruction T (diagR c) E) :
    ∃ i, T i i ≠ 0 ∧ ∀ j, j ≠ i → T i j = 0 := by
  obtain ⟨a,ha⟩ := repeated_score c
  by_contra hn
  apply not_constant h (a : ℂ)
  ext i j : 1
  rw [diagR,mul_diagonal,smul_apply,smul_eq_mul]
  by_cases e : c j = a
  · rw [e,mul_comm]
  have hz : T i j = 0 := by
    by_cases eq : i = j
    · subst i
      by_contra hm
      exact hn ⟨j,hm,fun l hl => entries_distinct h.first j l (ha j e l hl).symm⟩
    · exact entries_distinct h.first i j (ha j e i eq)
  rw [hz,mul_zero,zero_mul]

theorem anti_row {c : B → ℝ} (h : Obstruction T (diagR c) E) :
    ∃ i, ∀ j, ((c i + c j : ℝ) : ℂ) * E i j = 0 := by
  obtain ⟨i,hi,hz⟩ := surviving_row h
  refine ⟨i,fun j => ?_⟩
  have a := congrArg (fun X : Mat B => X i j) h.anti
  change (T * (diagR c * E + E * diagR c)) i j = (0 : Mat B) i j at a
  rw [Matrix.mul_apply, zero_apply] at a
  rw [sum_eq_single i] at a
  · have b := (mul_eq_zero.mp a).resolve_left hi
    simp only [add_apply, diagR, diagonal_mul, mul_diagonal] at b
    rw [Complex.ofReal_add,add_mul,mul_comm (c j : ℂ)]
    exact b
  · intro l _ hl
    rw [hz l hl,zero_mul]
  · simp

end CQC.Cover.Physical
