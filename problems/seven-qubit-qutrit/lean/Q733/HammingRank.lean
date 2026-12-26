import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Rank and coordinate tests for the finite part of the
classical-support obstruction. The diagonal Gram matrix can be singular. -/
namespace Q733.HammingRank
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder
set_option maxHeartbeats 1200000

theorem two_lists {T U I : Type*} [Fintype T] [Fintype U] [Fintype I]
    (X : Matrix T I ℂ) (Y Z : Matrix U I ℂ)
    (hy : Yᴴ * Y = Xᴴ * X) (hz : Zᴴ * Z = Xᴴ * X)
    (cross : Yᴴ * Z = 0) : 2 * X.rank ≤ Fintype.card U := by
  have a := Matrix.rank_add_rank_le_card_of_mul_eq_zero cross
  have b : Y.rank = X.rank := by
    rw [← rank_conjTranspose_mul_self Y, hy, rank_conjTranspose_mul_self]
  have c : Z.rank = X.rank := by
    rw [← rank_conjTranspose_mul_self Z, hz, rank_conjTranspose_mul_self]
  rw [rank_conjTranspose,b,c,← two_mul] at a
  exact a

theorem intersection_zero {T U I : Type*} [Fintype T] [Fintype U] [Fintype I]
    (X : Matrix T I ℂ) (Y : Matrix U I ℂ)
    (h : Xᴴ * X = Yᴴ * Y) (v : I → ℂ) (hv : X *ᵥ v = 0) :
    Y *ᵥ v = 0 := by
  rw [← Matrix.conjTranspose_mul_self_mulVec_eq_zero, ← h,
      Matrix.conjTranspose_mul_self_mulVec_eq_zero]
  exact hv

theorem rank_one (a b : ℂ)
    (diag : Complex.normSq a = Complex.normSq b) (cross : conj a * b = 0) :
    a=0 ∧ b=0 := by
  have e : a=0 ∨ b=0 := by simpa using mul_eq_zero.mp cross
  rcases e with ha|hb
  · have h : Complex.normSq b = 0 := by rw [← diag,ha]; simp
    exact ⟨ha,Complex.normSq_eq_zero.mp h⟩
  · have h : Complex.normSq a = 0 := by rw [diag,hb]; simp
    exact ⟨Complex.normSq_eq_zero.mp h,hb⟩

theorem proportional (a b : ℂ) (hb : b ≠ 0)
    (u v : Fin 2 → ℂ) (row : ∀ i, a * u i + b * v i = 0) :
    ∀ i, v i = -(a/b)*u i := by
  intro i
  rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hb]
  calc
    _ = b*v i := mul_comm _ _
    _ = _ := eq_neg_of_add_eq_zero_left (by rw [add_comm, row])

theorem kill_product (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    conj a*b ≠ 0 := by
  exact mul_ne_zero (by simpa) hb

end
end Q733.HammingRank
