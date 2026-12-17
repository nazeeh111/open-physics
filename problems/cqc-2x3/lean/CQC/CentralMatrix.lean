import CQC.Radial
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
A finite-dimensional inequality for the Jordan product in the
arithmetic and geometric mean quadratic form.  All matrices are complex.
The bound on left multiplication uses squared Euclidean lengths.
-/

noncomputable section
namespace CQC.CentralMatrix
open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix ι ι ℂ

/-- Squared Hilbert--Schmidt length. -/
def hs (P : Mat) : ℝ := (Pᴴ * P).trace.re

/-- Real trace of a square. -/
def cyclic (P : Mat) : ℝ := (P * P).trace.re

/-- Upper bound on the squared operator norm. -/
def Bound (P : Mat) (b : ℝ) : Prop :=
  ∀ v : ι → ℂ, (∑ i, ‖(P *ᵥ v) i‖^2) ≤ b * ∑ i, ‖v i‖^2

theorem hs_columns (P : Mat) : hs P = ∑ j, ∑ i, ‖P i j‖^2 := by
  simp only [hs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.star_def, Complex.mul_re, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]

theorem hs_nonneg (P : Mat) : 0 ≤ hs P := by
  rw [hs_columns]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem left_bound {U : Mat} {b : ℝ} (h : Bound U b) (P : Mat) :
    hs (U * P) ≤ b * hs P := by
  rw [hs_columns, hs_columns, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h (fun i => P i j)

theorem hs_star (P : Mat) : hs Pᴴ = hs P := by
  simp only [hs, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm P Pᴴ]

theorem right_bound {U : Mat} {b : ℝ} (h : Bound U b) (hu : Uᴴ = U)
    (P : Mat) : hs (P * U) ≤ b * hs P := by
  rw [← hs_star, Matrix.conjTranspose_mul, hu, ← hs_star P]
  exact left_bound h Pᴴ

theorem cyclic_star (P : Mat) : cyclic Pᴴ = cyclic P := by
  rw [cyclic, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, cyclic]
  simp [Complex.star_def]

theorem cyclic_swap (U V : Mat) : cyclic (U * V) = cyclic (V * U) := by
  unfold cyclic
  rw [Matrix.mul_assoc U V (U * V), Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

theorem reverse (U J T : Mat) (hu : Uᴴ = U) (hj : Jᴴ = J) (ht : Tᴴ = T) :
    cyclic (J * U * T) = cyclic (J * T * U) := by
  rw [← cyclic_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hu, hj, ht,
    ← Matrix.mul_assoc, cyclic_swap (T * U) J, Matrix.mul_assoc J]

/-- Twice the squared length of the Hermitian component. -/
def plus (P : Mat) := hs P + cyclic P

/-- Twice the squared length of the skew-Hermitian component. -/
def minus (P : Mat) := hs P - cyclic P

private theorem cross_star (P : Mat) : (Pᴴ * Pᴴ).trace.re = (P * P).trace.re :=
  cyclic_star P

theorem plus_nonneg (P : Mat) : 0 ≤ plus P := by
  have h := hs_nonneg (P + Pᴴ)
  simp only [hs, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re, cross_star,
    Matrix.trace_mul_comm P Pᴴ] at h
  unfold plus hs cyclic
  linarith

theorem minus_nonneg (P : Mat) : 0 ≤ minus P := by
  have h := hs_nonneg (P - Pᴴ)
  simp only [hs, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, cross_star,
    Matrix.trace_mul_comm P Pᴴ] at h
  unfold minus hs cyclic
  linarith

private theorem plus_parallelogram (P C : Mat) :
    plus (P+C) + plus (P-C) = 2 * (plus P + plus C) := by
  simp only [plus, hs, cyclic, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add,
    Matrix.trace_sub, Complex.add_re, Complex.sub_re]
  ring

private theorem minus_parallelogram (P C : Mat) (x y : ℝ) :
    minus (x • P + y • C) =
      x^2 * minus P + y^2 * minus C +
      x*y*(minus (P+C)-minus P-minus C) := by
  simp only [minus, hs, cyclic, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    star_trivial, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
  ring


private theorem minus_first (P C : Mat) :
    6 * minus C ≤ 42 * minus P + 7 * minus (P+C) := by
  have h := minus_nonneg ((7 : ℝ) • P + (1 : ℝ) • C)
  rw [minus_parallelogram] at h
  linarith

private theorem minus_second (C E : Mat) :
    12 * minus C - 28 * minus E ≤ 21 * minus (C-E) := by
  have h := minus_nonneg ((3 : ℝ) • C + (-7 : ℝ) • E)
  rw [minus_parallelogram] at h
  have h1 := minus_parallelogram C E 1 (-1)
  rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg] at h1
  linarith

/-- The sum of squares before the two operator bounds. -/
theorem six_products (P C E : Mat) (he : cyclic C = cyclic E) :
    hs (P+C) + 2 * cyclic (P+C) ≤
      6 * (hs P + hs E) + 9 * hs (C-E) := by
  have h1 := plus_parallelogram P C
  have h2 := plus_nonneg (P-C)
  have h3 := plus_nonneg (C-E)
  have h4 := minus_first P C
  have h5 := minus_second C E
  unfold plus at h1 h2 h3
  unfold minus at h4 h5
  linarith

/-- Gamma in the form evaluated on a Hermitian factor times T. -/
def gamma (H T : Mat) : ℝ :=
  (hs (H * T) + 2 * cyclic (H * T)) / 3

/-- Squared Hilbert--Schmidt length of the commutator, divided by two. -/
def skew (U T : Mat) : ℝ := hs (U*T - T*U) / 2

theorem hs_scale (t : ℝ) (P : Mat) : hs (t • P) = t^2 * hs P := by
  simp only [hs, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  ring

theorem cyclic_scale (t : ℝ) (P : Mat) : cyclic (t • P) = t^2 * cyclic P := by
  simp only [cyclic, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul]
  ring

/-- The matrix bound for the Jordan product, including singular weights T.
No dimension, trace normalization or commutation condition is needed. -/
theorem jordan (U J T : Mat) (hu : Uᴴ = U) (hj : Jᴴ = J) (ht : Tᴴ = T)
    {b c : ℝ} (hb : Bound U b) (hc : Bound J c) :
    gamma ((1/2 : ℝ) • (U*J + J*U)) T ≤ b * hs (J*T) + 3/2*c * skew U T := by
  have e := six_products (U*J*T) (J*U*T) (J*T*U) (reverse U J T hu hj ht)
  have p := left_bound hb (J*T)
  have d := right_bound hb hu (J*T)
  have h := left_bound hc (U*T-T*U)
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
  rw [← Matrix.mul_assoc] at p
  unfold gamma skew
  rw [Matrix.smul_mul, Matrix.add_mul, hs_scale, cyclic_scale]
  linarith only [e, p, d, h]

end CQC.CentralMatrix
