import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The unmarked enumerator identity, including the one-test relaxation.
This lemma assumes the nonnegative masses and the enumerator formula;
it does not require purity. -/

namespace Q733.Relaxed
noncomputable section

abbrev W := Fin 8
def row (i j : W) : ℤ :=
  let x : ℤ := j.val
  if i = 0 then 1 else if i = 1 then 21-4*x else
  (9*(7-x)*(6-x) - 6*x*(7-x) + x*(x-1))/2

def signRow (i j : W) : ℤ := (-1:ℤ)^j.val * row i j
def e (i j : W) : ℤ := if i = j then 1 else 0

set_option maxRecDepth 8000 in
theorem rows : ∀ j : W,
    2*(5*row 0 j+2*row 1 j+row 2 j)-4*(signRow 0 j+signRow 1 j) =
    128*(3*e 0 j+3*e 1 j+e 2 j+e 3 j) := by decide +kernel

def mass (A : W → ℝ) (r : W → ℤ) := ∑ j, (r j : ℝ) * A j
def D (k : ℝ) (A : W → ℝ) (i : W) := k * mass A (row i) / 128 - A i
def S (k : ℝ) (A : W → ℝ) (i : W) := k * mass A (signRow i) / 128

theorem balance (k : ℝ) (A : W → ℝ) :
    2*(5*D k A 0+2*D k A 1+D k A 2) = (3*k-10)*A 0 +
      (3*k-4)*A 1+(k-2)*A 2+k*A 3+4*(S k A 0+S k A 1) := by
  have eq (j : W) := congrArg (fun z : ℤ => (z : ℝ) * A j) (rows j)
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => eq j)
  push_cast at h
  simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, e, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  unfold D S mass
  linarith only [congrArg (fun z : ℝ => k*z) h]

theorem no_five (k : ℝ) (A : W → ℝ) (hk : 5 ≤ k) (h0 : A 0 = 1)
    (ha : ∀ i, 0 ≤ A i) (sd : 0 ≤ S k A 0 + S k A 1)
    (zero : D k A 0 = 0) (one : 2*D k A 1 + D k A 2 ≤ 2) : False := by
  have h := balance k A
  rw [h0, zero] at h
  linarith only [h, hk, one, sd,
    mul_nonneg (show 0 ≤ 3*k-4 by linarith) (ha 1),
    mul_nonneg (show 0 ≤ k-2 by linarith) (ha 2),
    mul_nonneg (show 0 ≤ k by linarith) (ha 3)]

theorem tight_four (A : W → ℝ) (h0 : A 0 = 1)
    (ha : ∀ i, 0 ≤ A i) (sd : 0 ≤ S 4 A 0 + S 4 A 1)
    (zero : D 4 A 0 = 0) (first : D 4 A 1 = 0) (two : D 4 A 2 ≤ 1) :
    D 4 A 2 = 1 ∧ A 1 = 0 ∧ A 2 = 0 ∧ A 3 = 0 ∧ S 4 A 0 + S 4 A 1 = 0 := by
  have h := balance 4 A
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h,h0,ha 1,ha 2,ha 3,sd,zero,first,two]

end
end Q733.Relaxed
