import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
An explicit three-use violation of the symmetrized Schwarz inequality in
Goel's criterion. The input uses the parity family studied by Aharodni.
The integer witness was obtained by solving the reduced Sylvester system.
This file checks it directly, without relying on the optimization.
-/

namespace QubitCapacity.Three

open Matrix
open scoped Matrix

abbrev I := Fin 8
abbrev M (R : Type) := Matrix I I R

def a : ℤ := 2213922215771245806174131558017190574851975711386938620173
def b : ℤ := 10000000000000000000000000000000000000000000000000000000000
def s : ℤ := (3 * b) ^ 3

def u : I → ℤ := fun i =>
  match i.val with
  | 1 | 2 | 4 => 10000000000000000000000000000000
  | 7 => 963962976678705626686338320621
  | _ => 0

def W : M ℤ := Matrix.of fun i j =>
  match i.val, j.val with
  | 0, 1 | 0, 2 | 0, 4 => -216126419041651321409290852568
  | 0, 7 => -15298442409042256014876367028
  | 1, 0 | 2, 0 | 4, 0 => 984825680399026984818647226653
  | 1, 3 | 1, 5 | 2, 3 | 2, 6 | 4, 5 | 4, 6 => -65938306747127758765778618307
  | 1, 6 | 2, 5 | 4, 3 => -128456314250870545036438725760
  | 3, 1 | 3, 2 | 5, 1 | 5, 4 | 6, 2 | 6, 4 => 4059213561482062463397248703969
  | 3, 4 | 5, 2 | 6, 1 => -625013250450542481294176755860
  | 3, 7 | 5, 7 | 6, 7 => 415180371141107824164448025953
  | 7, 0 => -546478731226388910961880501492
  | 7, 3 | 7, 5 | 7, 6 => 4189227860355128360169726186676
  | _, _ => 0

def flip (i : I) (h : ℕ) : I := ⟨(i.val ^^^ h) % 8, Nat.mod_lt _ (by decide)⟩

def same (i j : I) (h : ℕ) : Bool := (i.val &&& h) == (j.val &&& h)

/-- Integer numerator of depolarization on the bit selected by mask h. -/
def step (h : ℕ) (X : M ℤ) : M ℤ := Matrix.of fun i j =>
  if same i j h then (3*b - 2*a) * X i j + (2*a) * X (flip i h) (flip j h)
  else (3*b - 4*a) * X i j

def L (X : M ℤ) : M ℤ := step 4 (step 2 (step 1 X))

def defect : ℤ :=
  2 * ((L W *ᵥ u) ⬝ᵥ (L W *ᵥ u)) -
    s * (u ⬝ᵥ (L (Wᵀ * W + W * Wᵀ) *ᵥ u))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem strict : 0 < defect := by decide

noncomputable section

def q : ℝ := (a : ℝ) / b

/-- The adjoint is depolarization itself. Diagonal bits mix with their
bit-flipped partners and off-diagonal bits are damped. -/
def bit (h : ℕ) (X : M ℝ) : M ℝ := Matrix.of fun i j =>
  if same i j h then (1 - 2*q/3) * X i j + (2*q/3) * X (flip i h) (flip j h)
  else (1 - 4*q/3) * X i j

def T (X : M ℝ) : M ℝ := bit 4 (bit 2 (bit 1 X))

def liftM (X : M ℤ) : M ℝ := Matrix.of fun i j => (X i j : ℝ)
def liftV (x : I → ℤ) : I → ℝ := fun i => (x i : ℝ)

theorem cast_dot (x y : I → ℤ) :
    ((x ⬝ᵥ y : ℤ) : ℝ) = liftV x ⬝ᵥ liftV y := by
  simp [dotProduct, liftV]

theorem cast_mv (X : M ℤ) (x : I → ℤ) :
    liftV (X *ᵥ x) = liftM X *ᵥ liftV x := by
  ext i
  simp [liftV, liftM, mulVec, dotProduct]

theorem cast_quadratic (X : M ℤ) :
    liftM (Xᵀ * X + X * Xᵀ) = (liftM X)ᵀ * liftM X + liftM X * (liftM X)ᵀ := by
  ext i j
  simp [liftM, Matrix.mul_apply]

theorem cast_step (h : ℕ) (X : M ℤ) :
    liftM (step h X) = (3 * b : ℝ) • bit h (liftM X) := by
  have hb : (b : ℝ) ≠ 0 := by norm_num [b]
  ext i j
  simp only [liftM, Matrix.of_apply, step, bit, Matrix.smul_apply, smul_eq_mul, q]
  split <;> push_cast <;> field_simp <;> ring

theorem bit_smul (c : ℝ) (h : ℕ) (X : M ℝ) :
    bit h (c • X) = c • bit h X := by
  ext i j
  simp only [bit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split <;> ring

theorem cast_L (X : M ℤ) : liftM (L X) = (s : ℝ) • T (liftM X) := by
  simp only [L, cast_step, bit_smul, smul_smul, T, s]
  push_cast
  rw [pow_succ, pow_two]
  simp only [mul_assoc]

theorem smul_mv (c : ℝ) (X : M ℝ) (x : I → ℝ) :
    (c • X) *ᵥ x = c • (X *ᵥ x) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Goel's matrix inequality fails when evaluated at Z = Wᵀ and u. -/
theorem quadratic_failure :
    let X := liftM W
    let y := liftV u
    y ⬝ᵥ (T (Xᵀ * X + X * Xᵀ) *ᵥ y) < 2 * ((T X *ᵥ y) ⬝ᵥ (T X *ᵥ y)) := by
  have hi : 0 < (defect : ℝ) := Int.cast_pos.mpr strict
  have hs : 0 < (s : ℝ) := by norm_num [s, b]
  unfold defect at hi
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, cast_dot, cast_dot,
    cast_mv, cast_mv, cast_L, cast_L, cast_quadratic] at hi
  simp only [smul_mv, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hi
  dsimp only
  by_contra hn
  have h := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (mul_pos hs hs).le
  apply (not_lt.mpr h)
  rw [← sub_pos]
  convert hi using 1
  ring

end
end QubitCapacity.Three
