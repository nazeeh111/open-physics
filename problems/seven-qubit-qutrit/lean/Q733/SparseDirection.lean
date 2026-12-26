import Q733.Physical
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! A diagonal observable, the separated support test, and invariance
of homogeneous cross equations under a rowwise filter. -/
namespace Q733.SparseDirection
noncomputable section
open Q733.Binary Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1200000

def test (f : Ket → ℝ) : Op :=
  Matrix.diagonal fun i => (f i : ℂ)

theorem diagonal (V : Frame 3) (i : Fin 3) (f : Ket → ℝ) :
    ((cut V (test f)) i i).re = ∑ x, Complex.normSq (V x i) * f x := by
  rw [cut, Matrix.mul_assoc, test, Matrix.mul_apply, re_sum]
  apply sum_congr rfl
  intro x _
  rw [Matrix.conjTranspose_apply, Matrix.diagonal_mul, Complex.star_def]
  rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self]
  simp [mul_comm]

theorem identical (V : Frame 3) (i j : Fin 3) (f : Ket → ℝ)
    (z : ℂ) (h : cut V (test f) = z • (1 : Square 3)) :
    (∑ x, Complex.normSq (V x i) * f x) =
      ∑ x, Complex.normSq (V x j) * f x := by
  rw [← diagonal, ← diagonal, h]
  simp

variable {ι σ : Type*}

theorem moving_zero (S : Finset ι) (a b u v : ι → ℂ) (d : ℂ)
    (hn : ∀ i ∈ S, v i ≠ 0)
    (hv : ∀ i ∈ S, u i = d * v i)
    (h : ∑ i ∈ S, a i * b i = 0) :
    ∑ i ∈ S, (u i * a i) * (b i / v i) = 0 := by
  calc
    _ = ∑ i ∈ S, d * (a i * b i) := by
      apply sum_congr rfl
      intro i hi
      rw [hv i hi, ← mul_div_assoc]
      apply (div_eq_iff (hn i hi)).mpr
      ring
    _ = 0 := by rw [← mul_sum, h, mul_zero]

theorem nonpositive (T : Finset ι) (p f : ι → ℝ)
    (hp : ∀ i ∈ T, 0 ≤ p i)
    (hf : ∀ i ∈ T, p i ≠ 0 → f i ≤ 0) :
    ∑ i ∈ T, p i * f i ≤ 0 := by
  apply sum_nonpos
  intro i hi
  by_cases h : p i = 0
  · simp [h]
  exact mul_nonpos_of_nonneg_of_nonpos (hp i hi) (hf i hi h)

theorem combine (S : Finset ι) (K : Finset σ) (p : ι → ℝ)
    (q f : σ → ι → ℝ)
    (hq : ∀ j ∈ K, ∀ i ∈ S, 0 ≤ q j i)
    (testq : ∀ j ∈ K, ∀ i ∈ S, q j i ≠ 0 → f j i ≤ 0)
    (agree : ∀ j ∈ K, (∑ i ∈ S, p i * f j i) = ∑ i ∈ S, q j i * f j i) :
    ∑ i ∈ S, p i * (∑ j ∈ K, f j i) ≤ 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_nonpos
  intro j hj
  rw [agree j hj]
  exact nonpositive S (q j) (f j) (hq j hj) (testq j hj)

theorem strict_test (S : Finset ι) (p F : ι → ℝ)
    (h : ∑ i ∈ S, p i * F i ≤ 0)
    (a : ∀ i ∈ S, 0 ≤ p i * F i)
    (j : ι) (hj : j ∈ S) (p₀ : 0 < p j) (f₀ : 0 < F j) : False :=
  (not_lt.mpr ((single_le_sum a hj).trans h)) (mul_pos p₀ f₀)

end
end Q733.SparseDirection
