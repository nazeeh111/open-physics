import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! A complex two-column testing lemma. The skew matrix uses an ordinary
transpose. The quadratic tests use the conjugate transpose. -/

namespace Q733

open Matrix
open scoped Matrix
noncomputable section

variable {X F : Type}

/-- Alternating form on the two remaining logical coordinates. -/
def J : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i < j then 1 else if j < i then -1 else 0

def exterior (C : Matrix X (Fin 2) ℂ) : Matrix X X ℂ := C * J * Cᵀ

lemma exterior_entry (C : Matrix X (Fin 2) ℂ) (x y : X) :
    exterior C x y = C x 0 * C y 1 - C x 1 * C y 0 := by
  simp [exterior, J, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem exterior_swap (C : Matrix X (Fin 2) ℂ) (x y : X) :
    exterior C y x = -exterior C x y := by
  rw [exterior_entry, exterior_entry]
  ring

variable [Fintype X]

theorem exterior_ne_zero {C : Matrix X (Fin 2) ℂ}
    (iso : Cᴴ * C = 1) : exterior C ≠ 0 := by
  intro he
  have ht : Cᵀ * (Cᴴ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, iso, Matrix.transpose_one]
  have h : Cᴴ * exterior C * (Cᴴ)ᵀ = J := by
    unfold exterior
    calc
      _ = (Cᴴ * C) * J * (Cᵀ * (Cᴴ)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = J := by rw [iso, ht, Matrix.one_mul, Matrix.mul_one]
  rw [he, Matrix.mul_zero, Matrix.zero_mul] at h
  have t := congrArg (fun W : Matrix (Fin 2) (Fin 2) ℂ => W 0 1) h
  simp [J] at t

theorem exterior_test {C : Matrix X (Fin 2) ℂ} {E : Matrix X X ℂ}
    (test : Cᴴ * E * C = 0) :
    (exterior C)ᴴ * E * exterior C = 0 := by
  let B := J * Cᵀ
  have h : exterior C = C * B := Matrix.mul_assoc C J Cᵀ
  rw [h, Matrix.conjTranspose_mul]
  calc
    _ = Bᴴ * (Cᴴ * E * C) * B := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [test, Matrix.mul_zero, Matrix.zero_mul]

def energy (p : Matrix X X ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (p i j)

theorem energy_pos {p : Matrix X X ℂ} (h : p ≠ 0) : 0 < energy p := by
  have hp : ∃ i j, p i j ≠ 0 := by
    by_contra hn
    apply h
    ext i j
    by_contra hc
    exact hn ⟨i,j,hc⟩
  obtain ⟨i,j,hij⟩ := hp
  exact Finset.sum_pos' (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hij⟩⟩

/-- The independent coefficient checker verifies this identity after folding
both orientations of each minor and clearing the factor two. -/
def Certificate [Fintype F] (E : F → Matrix X X ℂ)
    (a b : F → X) (c : F → ℤ) : Prop :=
  ∀ p : Matrix X X ℂ, (∀ i j, p j i = -p i j) →
    2 * (∑ t, (c t : ℝ) * ((pᴴ * E t * p) (a t) (b t)).re) = energy p

theorem obstruction [Fintype F] {E : F → Matrix X X ℂ}
    {a b : F → X} {c : F → ℤ} (h : Certificate E a b c)
    (C : Matrix X (Fin 2) ℂ) (iso : Cᴴ * C = 1)
    (test : ∀ t, Cᴴ * E t * C = 0) : False := by
  have e := h (exterior C) (exterior_swap C)
  have q : ∀ t, (exterior C)ᴴ * E t * exterior C = 0 :=
    fun t => exterior_test (test t)
  simp only [q, Matrix.zero_apply, Complex.zero_re, mul_zero,
    Finset.sum_const_zero] at e
  exact (energy_pos (exterior_ne_zero iso)).ne e

/-- The fibre version may return several zero coefficients multiplied
by pure-state Bloch coordinates. -/
theorem bloch_forces {x y z p : ℝ}
    (unit : x^2 + y^2 + z^2 = 1)
    (h : p = 0 ∨ x*p = 0 ∧ y*p = 0 ∧ z*p = 0) : p = 0 := by
  rcases h with h | ⟨hx,hy,hz⟩
  · exact h
  calc
    p = (x^2 + y^2 + z^2) * p := by rw [unit, one_mul]
    _ = x*(x*p) + y*(y*p) + z*(z*p) := by ring
    _ = 0 := by simp [hx,hy,hz]

end
end Q733
