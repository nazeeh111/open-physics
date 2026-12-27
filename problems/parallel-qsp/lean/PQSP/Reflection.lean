import PQSP.Pivot

/-! Exact two-sided screening of reflected products. The numerical enclosure
of roots and the search for the initial allocation are external to this file. -/
noncomputable section
namespace PQSP.Reflection
open Finset
variable {ι : Type*}

def takePair (d : ℤ) (a b : ℝ) :=
  if d = 1 then a * a else if d = -1 then b * b else a * b

def change (d : ℤ) (a b : ℝ) : ℝ :=
  (d : ℝ) * (Real.log a - Real.log b)

lemma pair (d : ℤ) (a b : ℝ) (hd : -1 ≤ d ∧ d ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    takePair d a b = a*b * Real.exp (change d a b) := by
  have h : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases h with rfl | rfl | rfl
  · simp only [takePair, change, Int.cast_neg, Int.cast_one, neg_one_mul, neg_sub]
    rw [Real.exp_sub, Real.exp_log hb, Real.exp_log ha]
    norm_num
    field_simp
    ring
  · simp [takePair, change]
  · simp only [takePair, change, Int.cast_one, one_mul]
    rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
    norm_num
    field_simp
    ring

theorem reflected (s : Finset ι) (a b : ι → ℝ) (d : ι → ℤ)
    (hd : ∀ i ∈ s, -1 ≤ d i ∧ d i ≤ 1)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∏ i ∈ s, takePair (d i) (a i) (b i)) =
      (∏ i ∈ s, a i * b i) * Real.exp (∑ i ∈ s, change (d i) (a i) (b i)) := by
  rw [Real.exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun i hi => pair _ _ _ (hd i hi) (ha i hi) (hb i hi)

/-- Given the two opposite evaluations, the signed log difference is small. -/
theorem both (s : Finset ι) (a b : ι → ℝ) (d : ι → ℤ) (upper : ℝ)
    (hd : ∀ i ∈ s, -1 ≤ d i ∧ d i ≤ 1)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i)
    (left : (∏ i ∈ s, takePair (d i) (a i) (b i)) ≤ upper)
    (right : (∏ i ∈ s, takePair (d i) (b i) (a i)) ≤ upper) :
    |∑ i ∈ s, change (d i) (a i) (b i)| ≤ upper / (∏ i ∈ s, a i * b i) - 1 := by
  have pos : 0 < ∏ i ∈ s, a i * b i :=
    prod_pos fun i hi => mul_pos (ha i hi) (hb i hi)
  have h : (∑ i ∈ s, change (d i) (b i) (a i)) =
      -(∑ i ∈ s, change (d i) (a i) (b i)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro i hi
    unfold change
    ring
  rw [reflected s a b d hd ha hb] at left
  rw [reflected s b a d hd hb ha, h] at right
  have swap : (∏ i ∈ s, b i * a i) = ∏ i ∈ s, a i * b i :=
    prod_congr rfl fun i _ => mul_comm _ _
  rw [swap] at right
  rw [abs_le]
  constructor
  · have h' := (le_div_iff₀ pos).2 (by rw [mul_comm]; exact right :
        Real.exp (-(∑ i ∈ s, change (d i) (a i) (b i))) * (∏ i ∈ s, a i * b i) ≤ upper)
    linarith [Real.add_one_le_exp (-(∑ i ∈ s, change (d i) (a i) (b i)))]
  · have h' := (le_div_iff₀ pos).2 (by rw [mul_comm]; exact left :
        Real.exp (∑ i ∈ s, change (d i) (a i) (b i)) * (∏ i ∈ s, a i * b i) ≤ upper)
    linarith [Real.add_one_le_exp (∑ i ∈ s, change (d i) (a i) (b i))]

/-- Integer screening remains safe under independent coefficient errors. -/
theorem integer_band (s : Finset ι) (g e : ι → ℝ) (A d : ι → ℤ)
    (bound : ℝ) (hd : ∀ i ∈ s, |(d i : ℝ)| ≤ 1)
    (err : ∀ i ∈ s, |(A i : ℝ) - g i| ≤ e i)
    (h : |∑ i ∈ s, (d i : ℝ) * g i| ≤ bound) :
    |((∑ i ∈ s, d i * A i : ℤ) : ℝ)| ≤ bound + ∑ i ∈ s, e i := by
  push_cast
  have equal : (∑ i ∈ s, (d i : ℝ) * (A i : ℝ)) =
      (∑ i ∈ s, (d i : ℝ) * g i) +
      (∑ i ∈ s, (d i : ℝ) * ((A i : ℝ) - g i)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [equal]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hd i hi)).trans (err i hi)

end PQSP.Reflection
