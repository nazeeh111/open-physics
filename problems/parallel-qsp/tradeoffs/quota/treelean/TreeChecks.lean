import TreeOptimal

/-!
# Exact acceptance examples

One tree on six labels is written explicitly. Two further examples exercise
both parity choices for the case where nonzero labels outnumber one row.
-/

open Finset
namespace QuotaTree
namespace Tests

/-- Positive weights on labels 0 and 1, negative weight on 2, three zeros. -/
def three : Signs (Fin 6) where
  pos := {0,1}
  neg := {2}
  dis := by decide

/-- With at most one active label the positive count must exceed zero.
With two or three active labels it must exceed one. -/
def direct : Tree (Fin 6) :=
  .ask three.active 1
    (.ask three.pos 0 (.leaf false) (.leaf true))
    (.ask three.pos 1 (.leaf false) (.leaf true))

theorem direct_size : direct.leaves = 4 := rfl

theorem direct_depth : direct.depth = 2 := rfl

theorem direct_correct (S : Finset (Fin 6)) : direct.run S = three.test S := by
  have bound : hits three.active S ≤ 3 :=
    (card_le_card inter_subset_left).trans (show three.active.card ≤ 3 by decide)
  have counts := three.active_count S
  rw [three.test_eq]
  simp only [direct,Tree.run]
  split <;> split <;> symm <;> simp <;> omega

theorem direct_optimal (t : Tree (Fin 6)) (h : three.Decides 3 t) :
    direct.leaves ≤ t.leaves ∧ direct.depth ≤ t.depth := by
  obtain ⟨x,y⟩ := three.lower_room (r := 1) (by simp) (by decide)
    (by decide) (by decide) t h
  rw [direct_size,direct_depth]
  refine ⟨x, ?_⟩
  by_contra! bad
  have low := Nat.pow_le_pow_right (n := 2) (by decide) (show t.depth ≤ 1 by omega)
  omega

/-- Five nonzero labels, three zero labels and four labels per row. -/
def five : Signs (Fin 8) where
  pos := {0,1,2}
  neg := {3,4}
  dis := by decide

theorem even_dense (c d : ℕ) :
    (∃ t : Tree (Fin 8), five.Decides 4 t ∧ t.leaves ≤ c ∧ t.depth ≤ d) ↔
      4 ≤ c ∧ 4 ≤ 2^d :=
  five.budgets (m := 4) (r := 2) (by simp) (by decide) (by decide) c d

/-- Seven nonzero labels, three zero labels and five labels per row. -/
def seven : Signs (Fin 10) where
  pos := {0,1,2,3}
  neg := {4,5,6}
  dis := by decide

theorem odd_dense (c d : ℕ) :
    (∃ t : Tree (Fin 10), seven.Decides 5 t ∧ t.leaves ≤ c ∧ t.depth ≤ d) ↔
      4 ≤ c ∧ 4 ≤ 2^d :=
  seven.budgets (m := 5) (r := 3) (by simp) (by decide) (by decide) c d

end Tests
end QuotaTree
