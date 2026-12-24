import PQSP.Pivot

/-! A sum-free set carries at most half the law of the absolute difference
of two iid integer-valued variables. Only finite probability spaces are needed. -/
noncomputable section
namespace PQSP
open Finset

variable {ι : Type*} [Fintype ι]

theorem triangle_mass (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (edge : ι → ι → ℝ) (hs : ∀ i j, edge i j = edge j i)
    (hn : ∀ i j, 0 ≤ edge i j)
    (ht : ∀ i j, edge i j ≠ 0 → ∀ t, edge i t + edge j t ≤ 1) :
    (∑ i, p i * ∑ j, p j * edge i j) ≤ 1/2 := by
  let d (i : ι) := ∑ j, p j * edge i j
  have hd (i j : ι) (h : edge i j ≠ 0) : d i + d j ≤ 1 := by
    unfold d
    rw [← sum_add_distrib]
    refine le_trans ?_ h1.le
    exact sum_le_sum fun t _ => by
      rw [← mul_add]
      exact mul_le_of_le_one_right (hp _) (ht i j h t)
  have HB (i j : ι) :
      p i * p j * edge i j * (d i + d j) ≤ p i * p j * edge i j := by
    by_cases h : edge i j = 0
    · simp [h]
    · exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hp _) (hp _)) (hn _ _)) (hd i j h)
  have H := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => HB i j
  have E : (∑ i, ∑ j, p i * p j * edge i j * d i) = ∑ i, p i * (d i)^2 := by
    apply sum_congr rfl
    intro i _
    rw [← sum_mul, sq, ← mul_assoc]
    congr 1
    simp only [mul_assoc, d, mul_sum]
  have F : (∑ i, ∑ j, p i * p j * edge i j * d j) = ∑ i, p i * (d i)^2 := by
    rw [sum_comm, ← E]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i, mul_comm (p j)]
  simp only [mul_add, sum_add_distrib] at H
  rw [E,F] at H
  have hr : (∑ i, ∑ j, p i * p j * edge i j) = ∑ i, p i * d i := by
    simp only [d,mul_sum,mul_assoc]
  rw [hr] at H
  have hv : 0 ≤ ∑ i, (p i * (d i)^2 - p i * d i + p i * (1/4)) := by
    refine sum_nonneg fun i _ => ?_
    convert mul_nonneg (hp i) (sq_nonneg (d i - 1/2)) using 1
    ring
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,h1] at hv
  change (∑ i, p i*d i) ≤ 1/2
  linarith

theorem sum_free_mass (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (x : ι → ℤ) (S : Set ℕ) [DecidablePred (· ∈ S)]
    (free : ∀ a ∈ S, ∀ b ∈ S, a+b ∉ S) :
    (∑ i, p i * ∑ j, p j * (if (x i-x j).natAbs ∈ S then 1 else 0)) ≤ 1/2 := by
  let edge (i j : ι) : ℝ := if (x i-x j).natAbs ∈ S then 1 else 0
  apply triangle_mass p hp h1 edge
  · intro i j
    have he : (x i-x j).natAbs = (x j-x i).natAbs := by omega
    simp [edge,he]
  · intro i j; unfold edge; split <;> norm_num
  · intro i j h t
    have hij : (x i-x j).natAbs ∈ S := by simpa [edge] using h
    unfold edge
    split <;> split <;> try norm_num
    rename_i hi hj
    have add : (x i-x j).natAbs + (x i-x t).natAbs = (x j-x t).natAbs ∨
        (x i-x j).natAbs + (x j-x t).natAbs = (x i-x t).natAbs ∨
        (x i-x t).natAbs + (x j-x t).natAbs = (x i-x j).natAbs := by omega
    rcases add with e|e|e
    · exact free _ hij _ hi (e.symm ▸ hj)
    · exact free _ hij _ hj (e.symm ▸ hi)
    · exact free _ hi _ hj (e.symm ▸ hij)
end PQSP
