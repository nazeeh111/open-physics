import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Changes of root labels between two allocations

The pool has size `pool.card`. Labels distinguish occurrences even when their
root values agree. The larger allocation A gains h labels in total over B.
A label common to A and B contributes nothing to the difference of weights.
-/

namespace Tradeoffs.RootShift

open Finset

variable {α : Type*} [DecidableEq α]
variable {pool A B G L : Finset α} {d h : ℕ}

/-- Removing the common labels leaves disjoint gains and losses. Each gain
belongs to the larger allocation and lies outside the smaller one. -/
theorem gains_losses (hA : A ⊆ pool) (hB : B ⊆ pool)
    (cA : A.card = d + h) (cB : B.card = d) :
    d + h ≤ pool.card ∧
    A \ B ⊆ pool ∧ B \ A ⊆ pool ∧ Disjoint (A \ B) (B \ A) ∧
    (A \ B).card = (B \ A).card + h ∧
    (A \ B).card ≤ min (d + h) (pool.card - d) := by
  refine ⟨cA ▸ card_le_card hA, sdiff_subset.trans hA, sdiff_subset.trans hB,
    sdiff_disjoint.mono_right sdiff_subset, ?_, le_min ?_ ?_⟩
  · have ca := card_sdiff_add_card_inter A B
    have cb := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at cb
    omega
  · exact (card_le_card sdiff_subset).trans_eq cA
  · rw [← cB, ← card_sdiff hB]
    exact card_le_card (sdiff_subset_sdiff hA (Subset.refl B))

private theorem cancel_padding {X Y P : Finset α}
    (hXY : Disjoint X Y) (hXP : Disjoint X P) :
    (X ∪ P) \ (Y ∪ P) = X := by
  rw [sdiff_union_distrib, union_sdiff_right, sdiff_eq_self_of_disjoint hXP,
    union_sdiff_distrib, sdiff_eq_self_of_disjoint hXY, inter_eq_right.mpr subset_union_left]

/-- Choose exactly the unchanged labels from the unused part of the pool.
Both unions then have the requested sizes and recover the given differences. -/
theorem exists_padding (fit : d + h ≤ pool.card) (hG : G ⊆ pool) (hL : L ⊆ pool)
    (sep : Disjoint G L) (balance : G.card = L.card + h)
    (cap : G.card ≤ min (d + h) (pool.card - d)) :
    ∃ P ⊆ pool \ (G ∪ L), P.card = d - L.card ∧
      (G ∪ P).card = d + h ∧ (L ∪ P).card = d ∧
      (G ∪ P) \ (L ∪ P) = G ∧ (L ∪ P) \ (G ∪ P) = L := by
  have room : d - L.card ≤ (pool \ (G ∪ L)).card := by
    rw [card_sdiff (union_subset hG hL), card_union_of_disjoint sep]
    omega
  obtain ⟨P, hP, cP⟩ := exists_subset_card_eq room
  have hGP_LP : Disjoint (G ∪ L) P := disjoint_sdiff.mono_right hP
  obtain ⟨hGP, hLP⟩ := disjoint_union_left.mp hGP_LP
  refine ⟨P, hP, cP, ?_, ?_, cancel_padding sep hGP, cancel_padding sep.symm hLP⟩
  · rw [card_union_of_disjoint hGP]
    omega
  · rw [card_union_of_disjoint hLP]
    omega

/-- Exact characterization, including the ambient size condition to keep
natural subtraction valid when the requested sizes exceed the pool. -/
theorem reallocation_iff :
    (∃ A B : Finset α, A ⊆ pool ∧ B ⊆ pool ∧
      A.card = d + h ∧ B.card = d ∧ A \ B = G ∧ B \ A = L) ↔
    d + h ≤ pool.card ∧ G ⊆ pool ∧ L ⊆ pool ∧ Disjoint G L ∧
      G.card = L.card + h ∧ G.card ≤ min (d + h) (pool.card - d) := by
  constructor
  · rintro ⟨A, B, hA, hB, cA, cB, rfl, rfl⟩
    exact gains_losses hA hB cA cB
  · rintro ⟨fit, hG, hL, sep, balance, cap⟩
    obtain ⟨P, hP, _, cA, cB, gain, loss⟩ := exists_padding fit hG hL sep balance cap
    have hP' : P ⊆ pool := hP.trans sdiff_subset
    exact ⟨G ∪ P, L ∪ P, union_subset hG hP', union_subset hL hP', cA, cB, gain, loss⟩

variable {M : Type*} [AddCommGroup M]

/-- Common labels cancel for arbitrary additive weights, including vector weights. -/
theorem cancel_weights (w : α → M) (A B : Finset α) :
    (∑ i ∈ A, w i) - (∑ i ∈ B, w i) =
    (∑ i ∈ A \ B, w i) - (∑ i ∈ B \ A, w i) :=
  sum_sdiff_sub_sum_sdiff.symm

/-- The same weighted differences can be attained by full allocations and by
admissible disjoint gains and losses. -/
theorem weighted_shift_iff (w : α → M) (z : M) (fit : d + h ≤ pool.card) :
    (∃ A B : Finset α, A ⊆ pool ∧ B ⊆ pool ∧ A.card = d + h ∧ B.card = d ∧
      (∑ i ∈ A, w i) - (∑ i ∈ B, w i) = z) ↔
    (∃ G L : Finset α, G ⊆ pool ∧ L ⊆ pool ∧ Disjoint G L ∧
      G.card = L.card + h ∧ G.card ≤ min (d + h) (pool.card - d) ∧
      (∑ i ∈ G, w i) - (∑ i ∈ L, w i) = z) := by
  constructor
  · rintro ⟨A, B, hA, hB, cA, cB, hz⟩
    obtain ⟨_, hG, hL, sep, balance, cap⟩ := gains_losses hA hB cA cB
    exact ⟨A \ B, B \ A, hG, hL, sep, balance, cap, (cancel_weights w A B).symm.trans hz⟩
  · rintro ⟨G, L, hG, hL, sep, balance, cap, hz⟩
    obtain ⟨A, B, hA, hB, cA, cB, gain, loss⟩ :=
      reallocation_iff.mpr ⟨fit, hG, hL, sep, balance, cap⟩
    refine ⟨A, B, hA, hB, cA, cB, ?_⟩
    rw [cancel_weights, gain, loss, hz]

#print axioms gains_losses
#print axioms exists_padding
#print axioms reallocation_iff
#print axioms cancel_weights
#print axioms weighted_shift_iff

end Tradeoffs.RootShift
