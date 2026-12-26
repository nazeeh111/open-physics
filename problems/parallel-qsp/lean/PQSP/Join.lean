import PQSP.Pivot

/-! Soundness of the comparison stage of the two-thread algorithm given
individual lower samples and continuous norm bounds. -/
noncomputable section
namespace PQSP.Join
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The two independently partitioned half-products lower-bound the bin
objective.  The two probes need not agree.  No strict positivity is needed. -/
theorem sample (U H A : Finset ι) (v w X Y : ι → ℝ) (value : ℝ)
    (vx : ∀ i ∈ U, 0 ≤ v i ∧ v i ≤ X i)
    (wy : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ Y i)
    (bound : (∏ i ∈ U, if i ∈ A then X i else Y i) ≤ value) :
    (∏ i ∈ U.filter (· ∈ H), if i ∈ A then v i else w i) *
    (∏ i ∈ U.filter (· ∉ H), if i ∈ A then v i else w i) ≤ value := by
  rw [prod_filter_mul_prod_filter_not U (fun i => i ∈ H)
       (fun i => if i ∈ A then v i else w i)]
  refine le_trans (prod_le_prod ?_ ?_) bound
  · intro i hi
    split
    · exact (vx i hi).1
    · exact (wy i hi).1
  · intro i hi
    split
    · exact (vx i hi).2
    · exact (wy i hi).2

variable {α β : Type*}

/-- All surviving assignments have the same true cost as the incumbent.
The minimum with its lower witness is essential for a loose enclosure. -/
theorem coverage (legal : Set α) (cuts : Set β) (cost : α → ℝ)
    (left right : α → β → ℝ) (a : α) (T lo hi q : ℝ)
    (witness : lo ≤ cost a ∧ cost a ≤ hi)
    (lower : ∀ i ∈ legal, ∀ j ∈ cuts, left i j * right i j ≤ cost i)
    (survive : ∀ i ∈ legal, (∀ j ∈ cuts, left i j * right i j < T) →
      cost i = cost a) (price : 1 ≤ q) (cutoff : hi ≤ q*T)
    (positive : 0 ≤ cost a) :
    ∀ i ∈ legal, min lo T ≤ cost i ∧ cost a ≤ q * cost i := by
  intro i hi'
  by_cases h : ∀ j ∈ cuts, left i j * right i j < T
  · rw [survive i hi' h]
    exact ⟨(min_le_left _ _).trans witness.1, le_mul_of_one_le_left positive price⟩
  · push_neg at h
    obtain ⟨j, hj, hb⟩ := h
    have ht := hb.trans (lower i hi' j hj)
    exact ⟨(min_le_right _ _).trans ht, witness.2.trans
      (cutoff.trans (mul_le_mul_of_nonneg_left ht (by linarith)))⟩

end PQSP.Join
