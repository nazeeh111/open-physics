import TreeSearch
import TreeSigns

/-!
# Exact complexity for three weights

First locate the pair of adjacent possible counts containing the count of
the smaller of the active and zero groups. One more question then suffices.
The two choices of the final group cover both parities of the row size.
-/

open Finset
namespace QuotaTree
namespace Signs

variable {α : Type*} [DecidableEq α] [Fintype α]
variable (w : Signs α) {m r : ℕ}

/-- Query active labels when there are at most m of them. Otherwise query
the zero labels. -/
def group (m e : ℕ) : Finset α := if e ≤ m then w.active else w.activeᶜ

/-- The continuation after observing half of the queried count, rounded down. -/
def finish (m e j : ℕ) : Tree α :=
  if e ≤ m then .ask w.pos j (.leaf false) (.leaf true)
  else if m%2 = 1 then .ask w.pos (m/2-j) (.leaf false) (.leaf true)
  else .ask w.neg (m/2-1-j) (.leaf true) (.leaf false)

omit [Fintype α] [DecidableEq α] in
theorem finish_size (m e j : ℕ) : (w.finish m e j).leaves = 2 := by
  unfold finish
  split_ifs <;> rfl

omit [Fintype α] [DecidableEq α] in
theorem finish_depth (m e j : ℕ) : (w.finish m e j).depth ≤ 1 := by
  unfold finish
  split_ifs <;> exact le_rfl

theorem group_card (size : Fintype.card α = 2*m)
    (hp : w.pos.card = r+1) (hn : w.neg.card = r) :
    (w.group m (2*r+1)).card = min (2*r+1) (2*m-(2*r+1)) := by
  have h : w.active.card = 2*r+1 := by rw [active_card,hp,hn]; omega
  unfold group
  split
  · omega
  · rw [card_compl]; omega

theorem finish_rule (size : Fintype.card α = 2*m)
    (hp : w.pos.card = r+1) (hn : w.neg.card = r)
    {S : Finset α} (row : S.card = m) :
    (w.finish m (2*r+1) (hits (w.group m (2*r+1)) S / 2)).run S = w.test S := by
  have actual := card_le_univ w.active
  rw [active_card,hp,hn] at actual
  have part := Chain.hits_parts w.active S
  have active := w.active_count S
  have lim : hits (w.group m (2*r+1)) S ≤ (w.group m (2*r+1)).card :=
    card_le_card inter_subset_left
  rw [w.group_card size hp hn] at lim
  rw [w.test_eq]
  unfold group finish
  by_cases h : 2*r+1 ≤ m
  · simp only [if_pos h,Tree.run]
    split <;> symm <;> simp <;> omega
  · simp only [group,if_neg h] at lim
    simp only [if_neg h]
    by_cases odd : m%2 = 1
    · simp only [if_pos odd,Tree.run]
      split <;> symm <;> simp <;> omega
    · simp only [if_neg odd,Tree.run]
      split <;> symm <;> simp <;> omega

/-- For each permissible depth there is a single tree attaining the lower
bound on leaves and respecting that depth. -/
theorem upper (size : Fintype.card α = 2*m)
    (hp : w.pos.card = r+1) (hn : w.neg.card = r)
    (d : ℕ) (space : min (2*r+1) (2*m-(2*r+1)) + 1 ≤ 2^d) :
    ∃ t : Tree α, w.Decides m t ∧
      t.leaves = min (2*r+1) (2*m-(2*r+1)) + 1 ∧ t.depth ≤ d := by
  let L := min (2*r+1) (2*m-(2*r+1))
  have actual := card_le_univ w.active
  rw [active_card,hp,hn] at actual
  have pos : 0 < L := by unfold L; omega
  have pairs : 2*(L/2+1) = L+1 := by unfold L; omega
  change L+1 ≤ 2^d at space
  cases d with
  | zero =>
    rw [pow_zero] at space
    omega
  | succ d =>
    rw [pow_succ] at space
    obtain ⟨t, count, deep, solves⟩ := Tree.search (w.group m (2*r+1))
      (fun x => x/2) (fun u => 2*u+1) (fun x u => show x/2 ≤ u ↔ x ≤ 2*u+1 by omega)
      (w.finish m (2*r+1)) 2 1 (w.finish_size _ _) (w.finish_depth _ _)
      d 0 (L/2+1) (by omega) (by omega)
    refine ⟨t, ?_, count.trans pairs, by omega⟩
    intro S row
    have lim : hits (w.group m (2*r+1)) S ≤ L :=
      (card_le_card inter_subset_left).trans_eq (w.group_card size hp hn)
    exact (solves S (Nat.zero_le _)
      (show hits (w.group m (2*r+1)) S / 2 < 0+(L/2+1) by omega)).trans (w.finish_rule size hp hn row)

/-- A simultaneous feasibility criterion for a leaf cap and a depth cap. -/
theorem budgets (size : Fintype.card α = 2*m)
    (hp : w.pos.card = r+1) (hn : w.neg.card = r) (leaves depth : ℕ) :
    (∃ t : Tree α, w.Decides m t ∧ t.leaves ≤ leaves ∧ t.depth ≤ depth) ↔
      min (2*r+1) (2*m-(2*r+1)) + 1 ≤ leaves ∧
      min (2*r+1) (2*m-(2*r+1)) + 1 ≤ 2^depth := by
  constructor
  · rintro ⟨t, ht, a, b⟩
    obtain ⟨x,y⟩ := w.lower size hp hn t ht
    exact ⟨x.trans a, y.trans (Nat.pow_le_pow_right (by decide) b)⟩
  · rintro ⟨a,b⟩
    obtain ⟨t,ht,c,e⟩ := w.upper size hp hn depth b
    exact ⟨t,ht,c.le.trans a,e⟩

end Signs
end QuotaTree
