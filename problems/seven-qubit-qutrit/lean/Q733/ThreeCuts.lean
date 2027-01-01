import Q733.SpinSpaces
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
Three cuts on the eight mixed directions. The coordinate maps, their
dimension estimates, the restricted odd trace, and local tangent identities
are independent of the physical origin of the entries.
-/
namespace Q733.ThreeCuts
open Module Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1300000

abbrev Coord (n : ℕ) := Fin n → ℂ

theorem room {a b : ℕ} (f : Coord a →ₗ[ℂ] Coord b) :
    a ≤ b + finrank ℂ (LinearMap.ker f) := by
  have h := (LinearMap.range f).finrank_le
  have t := f.finrank_range_add_finrank_ker
  have ha : finrank ℂ (Coord a) = a := by simp [Coord, Module.finrank_pi]
  have hb : finrank ℂ (Coord b) = b := by simp [Coord, Module.finrank_pi]
  rw [hb] at h
  rw [ha] at t
  omega

theorem three_cuts (f : Coord 8 →ₗ[ℂ] Coord 3) :
    5 ≤ finrank ℂ (LinearMap.ker f) := by
  have := room f
  omega

theorem six_quadrics (w : Coord 15 →ₗ[ℂ] Coord 9) :
    6 ≤ finrank ℂ (LinearMap.ker w) := by
  have := room w
  omega

theorem forced_equality {X : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (B M : Submodule ℂ X) (h : B ≤ M)
    (lo : 6 ≤ finrank ℂ B) (hi : finrank ℂ M ≤ 6) : B = M :=
  Submodule.eq_of_le_of_finrank_le h (hi.trans lo)

/-- A missing vector in the four-dimensional range of the restricted pencil
and a one-dimensional kernel give the tangent bound. -/
theorem tangent_bound {X : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (f : X →ₗ[ℂ] Coord 4)
    (ker : finrank ℂ (LinearMap.ker f) ≤ 1)
    (b : Coord 4) (miss : b ∉ LinearMap.range f) : finrank ℂ X ≤ 4 := by
  have h : LinearMap.range f < ⊤ :=
    lt_top_iff_ne_top.mpr (by intro e; exact miss (by rw [e]; trivial))
  have e := Submodule.finrank_lt_finrank_of_lt h
  have t := f.finrank_range_add_finrank_ker
  have a : finrank ℂ (⊤ : Submodule ℂ (Coord 4)) = 4 := by
    simp [Coord, Module.finrank_pi]
  rw [a] at e
  omega

theorem tangency {X Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Z] [Module ℂ Z]
    (T U : X →ₗ[ℂ] Z) (lam : ℂ) (y z : X)
    (hz : lam • T z - U z = T y) : U z = T (lam • z - y) := by
  rw [map_sub, map_smul]
  rw [← hz]
  abel

/-- Each ordered contraction in the odd test reduces to a two by two trace. -/
abbrev Small := Matrix (Fin 2) (Fin 2) ℂ

theorem odd_zero (A B C : Small)
    (a : A 0 0 = 0 ∧ A 1 1 = 0)
    (b : B 0 0 = 0 ∧ B 1 1 = 0)
    (c : C 0 0 = 0 ∧ C 1 1 = 0) : Matrix.trace (A * B * C) = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, a.1, a.2, b.1, b.2, c.1, c.2]

theorem diagonal_to_odd (D : Small) (d : D 0 1 = 0 ∧ D 1 0 = 0) :
    (Q733.J * D) 0 0 = 0 ∧ (Q733.J * D) 1 1 = 0 := by
  simp [Q733.J, Matrix.mul_apply, Fin.sum_univ_two, d.1, d.2]

theorem odd_trace (D E F : Small) (d : D 0 1 = 0 ∧ D 1 0 = 0)
    (e : E 0 1 = 0 ∧ E 1 0 = 0) (f : F 0 1 = 0 ∧ F 1 0 = 0) :
    Matrix.trace ((Q733.J * D) * (Q733.J * E) * (Q733.J * F)) = 0 :=
  odd_zero _ _ _ (diagonal_to_odd D d) (diagonal_to_odd E e) (diagonal_to_odd F f)

/-- The four-index Plücker relation, with every coordinate allowed to vanish. -/
def pair (x y : Coord 4) (a b : Fin 4) : ℂ := x a*y b - x b*y a

theorem decomposable (x y : Coord 4) :
    pair x y 0 1 * pair x y 2 3 - pair x y 0 2 * pair x y 1 3 +
    pair x y 0 3 * pair x y 1 2 = 0 := by
  unfold pair
  ring

theorem linearized (p q r t : Coord 4) :
    let Y := pair p q
    let Z := fun i j => pair p r i j + pair t q i j
    Y 0 1 * Z 2 3 + Z 0 1 * Y 2 3 - Y 0 2 * Z 1 3 - Z 0 2 * Y 1 3 +
    Y 0 3 * Z 1 2 + Z 0 3 * Y 1 2 = 0 := by
  dsimp [pair]
  ring

def outer (x y : Coord 3) : SpinSpaces.Block := Matrix.of fun i j => x i * y j

theorem mixed_trace (p q r t : Coord 3) :
    Matrix.trace (outer p r + outer t q) = SpinSpaces.dot p r + SpinSpaces.dot t q := by
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, outer, SpinSpaces.dot]
  ring

theorem mixed_support (p q r t b : Coord 3) (h : SpinSpaces.dot q b = 1) (i : Fin 3) :
    ((outer p r + outer t q) *ᵥ b) i = p i * SpinSpaces.dot r b + t i := by
  simp [Matrix.mulVec, dotProduct, outer, Fin.sum_univ_succ]
  unfold SpinSpaces.dot at *
  linear_combination t i * h

/-- The explicit separated equations used for the six transverse points. -/
def leftFour (x : Coord 3) : Coord 4 := ![x 0, x 1, x 2, x 0 + x 1 + x 2]

def rightFour (y : Coord 3) : Coord 4 :=
  let h := (y 0+y 1+y 2)/4
  ![y 0-h, y 1-h, y 2-h, h]

theorem trace_split (x y : Coord 3) :
    ∑ i : Fin 4, leftFour x i * rightFour y i = SpinSpaces.dot x y := by
  simp [leftFour, rightFour, Fin.sum_univ_succ, SpinSpaces.dot]
  ring

theorem separated {I : Type} [Fintype I] [DecidableEq I] (z : I → I → ℂ)
    (off : ∀ i j, i ≠ j → z i j = 0) (on : ∀ i, z i i ≠ 0)
    (c : I → ℂ) (h : ∀ j, ∑ i, c i * z i j = 0) : ∀ i, c i = 0 := by
  intro j
  have eq : c j * z j j = 0 := by
    have g := h j
    rw [Finset.sum_eq_single j] at g
    · exact g
    · intro i _ hij
      rw [off i j hij, mul_zero]
    · simp
  exact (mul_eq_zero.mp eq).resolve_right (on j)

theorem conic_counts (d : ℕ) (hd : 2 ≤ d) :
    (d + 1) - (d - 1) = 2 ∧ 2*d+1 ≠ 6 := by omega

theorem lift_residue (d m : ℕ) (lb : 6 ≤ d) (r : d ≤ m) (measured : m ≤ 6) :
    d = 6 ∧ m = 6 := by omega

theorem retained_root (n a : ℕ) (h : 0 < a) (bound : a < n) :
    a < min n (a+a) := by omega

theorem separation_rank (X : SpinSpaces.Block)
    (h : ∀ i j, (if i = j then Matrix.trace X else (0 : ℂ)) - X j i = 0) :
    X = 0 := by
  have c (i : Fin 3) : X i i = Matrix.trace X := by
    have w := h i i
    rw [if_pos rfl] at w
    exact (sub_eq_zero.mp w).symm
  have t : Matrix.trace X = 0 := by
    have w : Matrix.trace X = Matrix.trace X + Matrix.trace X + Matrix.trace X := by
      conv_lhs => rw [Matrix.trace, Fin.sum_univ_succ]
      simp [Fin.sum_univ_succ, c]
      ring
    linear_combination -(1/2 : ℂ) * w
  ext i j
  have w := h j i
  simp [t] at w
  exact w

end
end Q733.ThreeCuts
