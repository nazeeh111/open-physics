import Tradeoffs.Cover
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Strict row certificates and two possible boundary charges. -/

noncomputable section
open Finset
namespace Tradeoffs

/-- The two labelled partitions cover the same objects. A chosen row
may be overpriced, provided every row outside the chosen partition
is strictly underpriced. -/
theorem strict_prices {α : Type} [DecidableEq α]
    (A B : Finset (Finset α)) (p : α → ℝ) (c : Finset α → ℝ)
    (p_pos : ∀ i, 0 < p i) (c_pos : ∀ T, 0 < c T)
    (da : (↑A : Set (Finset α)).PairwiseDisjoint id)
    (db : (↑B : Set (Finset α)).PairwiseDisjoint id)
    (same : A.biUnion id = B.biUnion id)
    (new_row : ∃ T ∈ B, T ∉ A)
    (selected : ∀ T ∈ A, c T ≤ ∏ i ∈ T, p i)
    (other : ∀ T ∈ B, T ∉ A → (∏ i ∈ T, p i) < c T) :
    (∏ T ∈ A, c T) < ∏ T ∈ B, c T := by
  let u (T : Finset α) := ∏ i ∈ T, p i
  let r (T : Finset α) := c T / u T
  have hu (T : Finset α) : 0 < u T := prod_pos fun i _ => p_pos i
  have hr (T : Finset α) : 0 < r T := div_pos (c_pos T) (hu T)
  have eq : (∏ T ∈ A, u T) = ∏ T ∈ B, u T := by
    have h := congrArg (fun s : Finset α => ∏ i ∈ s, p i) same
    simp only [prod_biUnion da, prod_biUnion db] at h
    exact h
  have h : (∏ T ∈ A, r T) < ∏ T ∈ B, r T := by
    calc
      (∏ T ∈ A, r T) ≤ ∏ T ∈ A, if T ∈ B then r T else 1 := by
        apply prod_le_prod (fun T _ => (hr T).le)
        intro T hT
        split
        · exact le_rfl
        · exact (div_le_one (hu T)).mpr (selected T hT)
      _ = ∏ T ∈ B, if T ∈ A then r T else 1 := by
        rw [← prod_filter, ← prod_filter, filter_mem_eq_inter, filter_mem_eq_inter,
            inter_comm]
      _ < ∏ T ∈ B, r T := by
        apply prod_lt_prod
        · intro T _
          split
          · exact hr T
          · exact zero_lt_one
        · intro T hT
          split
          · exact le_rfl
          · exact ((one_lt_div (hu T)).mpr (other T hT (by assumption))).le
        · obtain ⟨T,hT,hn⟩ := new_row
          refine ⟨T,hT,?_⟩
          rw [if_neg hn]
          exact (one_lt_div (hu T)).mpr (other T hT hn)
  simp only [r, prod_div_distrib, eq] at h
  exact (div_lt_div_iff_of_pos_right (prod_pos fun T _ => hu T)).mp h

end Tradeoffs
