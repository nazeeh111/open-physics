import Q733.Exterior
import Q733.SparseMinors
import Mathlib.Tactic.Linarith

/-! Marked-minor implications with arbitrary low means. Only the reference
word is assigned a specific support in the finite calculation. -/
namespace Q733.NullityMinors
noncomputable section
open Matrix Q733.SparseMinors
open scoped Matrix ComplexConjugate
set_option maxHeartbeats 1200000

variable {X : Type} [Fintype X]

theorem scalar_compression (C : Matrix X (Fin 2) ℂ) (E : Matrix X X ℂ) (r : ℂ)
    (h : Cᴴ * E * C = r • (Cᴴ * C)) :
    (exterior C)ᴴ * E * exterior C = r • ((exterior C)ᴴ * exterior C) := by
  let B := J * Cᵀ
  have g : exterior C = C * B := Matrix.mul_assoc C J Cᵀ
  rw [g, Matrix.conjTranspose_mul]
  calc
    _ = Bᴴ * (Cᴴ * E * C) * B := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]

theorem marked_zero (C : Matrix X (Fin 2) ℂ) (u : Matrix Unit X ℂ)
    (h : u * C = 0) : u * exterior C = 0 := by
  unfold exterior
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.zero_mul, Matrix.zero_mul]

theorem joint_minors (a b c d : Row)
    (u : minor a b ≠ 0) (v : minor c d ≠ 0) :
    (minor a c ≠ 0 ∧ minor b d ≠ 0) ∨ (minor a d ≠ 0 ∧ minor b c ≠ 0) := by
  by_cases h : minor a c * minor b d = 0
  · right
    have w : minor a d * minor b c ≠ 0 := by
      intro e
      apply mul_ne_zero u v
      linear_combination plucker a b c d + h - e
    exact ⟨fun e => w (by rw [e, zero_mul]),fun e => w (by rw [e, mul_zero])⟩
  · left
    exact ⟨fun e => h (by rw [e, zero_mul]),fun e => h (by rw [e, mul_zero])⟩

theorem neighbors (a b c : Row) (u : minor a b ≠ 0)
    (v : minor a c = 0) (w : minor b c = 0) :
    c 0 = 0 ∧ c 1 = 0 := by
  unfold minor at *
  constructor
  · apply (mul_eq_zero.mp _).resolve_left u
    linear_combination (b 0)*v - (a 0)*w
  · apply (mul_eq_zero.mp _).resolve_left u
    linear_combination (b 1)*v - (a 1)*w

theorem phase_conflict (z t a b : ℂ)
    (ind : z * conj t ≠ conj z * t)
    (h : z*a + conj z*b = 0) (k : t*a + conj t*b = 0) :
    a=0 ∧ b=0 := by
  have d := sub_ne_zero.mpr ind
  obtain ⟨p,q⟩ := two_rows a b z (conj z) t (conj t) h k
  exact ⟨(mul_eq_zero.mp p).resolve_left d,(mul_eq_zero.mp q).resolve_left d⟩

theorem conditional_reverse (a b x y : ℂ)
    (h : conj a * x + conj b * y = 0) :
    Complex.normSq a * Complex.normSq x = Complex.normSq b * Complex.normSq y := by
  have eq := congrArg Complex.normSq (eq_neg_of_add_eq_zero_left h)
  simpa only [map_mul, Complex.normSq_neg, Complex.normSq_conj] using eq

theorem endpoint (x y z : ℝ)
    (eq : x = (1-y)*x + y*z) (lt : z < x) : y=0 := by
  have h : y*(x-z)=0 := by linear_combination eq
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (ne_of_gt lt))

end
end Q733.NullityMinors
