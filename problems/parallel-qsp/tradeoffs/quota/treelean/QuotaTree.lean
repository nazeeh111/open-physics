import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Quota trees and chains of promised rows

The labels are arbitrary. A row is a finite set. Every node chooses its
own group and quota, and its children may ask entirely different questions.
The promise constrains tree outputs only on the indicated rows.
-/

open Finset
namespace QuotaTree
variable {α : Type*}

/-- Number of selected labels that lie in the queried group. -/
def hits [DecidableEq α] (G S : Finset α) : ℕ := (G ∩ S).card

/-- A binary tree. The first child is used at counts at most the quota. -/
inductive Tree (α : Type*) where
  | leaf (value : Bool)
  | ask (group : Finset α) (quota : ℕ) (low high : Tree α)

namespace Tree

def run [DecidableEq α] : Tree α → Finset α → Bool
  | .leaf b, _ => b
  | .ask G d low high, S =>
    if hits G S ≤ d then low.run S else high.run S

def leaves : Tree α → ℕ
  | .leaf _ => 1
  | .ask _ _ low high => low.leaves + high.leaves

def depth : Tree α → ℕ
  | .leaf _ => 0
  | .ask _ _ low high => max low.depth high.depth + 1

theorem count_by_depth (t : Tree α) : t.leaves ≤ 2^t.depth := by
  induction t with
  | leaf b => simp [leaves,depth]
  | ask G d low high a b =>
    simp only [leaves,depth,pow_succ,Nat.mul_two]
    exact Nat.add_le_add
      (a.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (b.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

end Tree

/-- At level i choose k-i members of the pool in addition to the fixed set.
The length L is the number of transitions, so there are L+1 levels. -/
structure Chain (α : Type*) where
  L : ℕ
  k : ℕ
  fixed : ℕ → Finset α
  pool : Finset α
  answer : ℕ → Bool

namespace Chain

/-- Successive fixed sets grow by one label. The pool may have more than k
members, and initially the fixed set need not be empty. -/
structure Valid (P : Chain α) : Prop where
  enough : P.L ≤ P.k
  room : P.k ≤ P.pool.card
  nested : ∀ i j, i ≤ j → j ≤ P.L → P.fixed i ⊆ P.fixed j
  growth : ∀ i, i ≤ P.L → (P.fixed i).card = (P.fixed 0).card + i
  apart : ∀ i, i ≤ P.L → Disjoint (P.fixed i) P.pool
  changes : ∀ i, i < P.L → P.answer i ≠ P.answer (i+1)

/-- Legal pool choices at one of the levels. -/
def Legal (P : Chain α) (i : ℕ) (C : Finset α) : Prop :=
  i ≤ P.L ∧ C ⊆ P.pool ∧ C.card + i = P.k

/-- Keep levels a through a+l. Freeze J as selected, and allow only B
as the residual pool. At its first level the new problem asks for b choices. -/
structure Window (P : Chain α) (a l b : ℕ) (J B : Finset α) : Prop where
  stops : a+l ≤ P.L
  enough : l ≤ b
  room : b ≤ B.card
  freeze : J ⊆ P.pool
  pool : B ⊆ P.pool
  apart : Disjoint J B
  count : J.card+b+a = P.k

variable {P : Chain α} {a l b i j : ℕ} {C D J B : Finset α}

theorem choice {T : Finset α} {s : ℕ} (h : s ≤ T.card) :
    ∃ D ⊆ T, D.card = s := by
  obtain ⟨D, _, sub, r⟩ := exists_subsuperset_card_eq (empty_subset T) (by simp) h
  exact ⟨D,sub,r⟩

theorem live (valid : P.Valid) (hi : i ≤ P.L) : ∃ C, P.Legal i C := by
  have he := valid.enough
  have hr := valid.room
  obtain ⟨C, sub, len⟩ := choice (by omega : P.k-i ≤ P.pool.card)
  exact ⟨C,hi,sub,by omega⟩

variable [DecidableEq α]

def row (P : Chain α) (i : ℕ) (C : Finset α) := P.fixed i ∪ C

def Solved (P : Chain α) (t : Tree α) : Prop :=
  ∀ i C, P.Legal i C → t.run (P.row i C) = P.answer i

def cut (P : Chain α) (a l b : ℕ) (J B : Finset α) : Chain α where
  L := l
  k := b
  fixed i := P.fixed (a+i) ∪ J
  pool := B
  answer i := P.answer (a+i)

theorem row_size (valid : P.Valid) (ok : P.Legal i C) :
    (P.row i C).card = (P.fixed 0).card + P.k := by
  rw [row, card_union_of_disjoint (disjoint_of_subset_right ok.2.1 (valid.apart i ok.1)),
    valid.growth i ok.1]
  have := ok.2.2
  omega

theorem cut_valid (valid : P.Valid) (w : P.Window a l b J B) :
    (P.cut a l b J B).Valid := by
  have stop := w.stops
  refine ⟨w.enough,w.room,?_,?_,?_,?_⟩
  · intro u v le hv
    change v ≤ l at hv
    exact union_subset_union (valid.nested (a+u) (a+v) (by omega) (by omega)) (Subset.refl _)
  · intro u hu
    change u ≤ l at hu
    have h (t) (ht : t ≤ P.L) :=
      card_union_of_disjoint (disjoint_of_subset_right w.freeze (valid.apart t ht))
    change (P.fixed (a+u) ∪ J).card = (P.fixed (a+0) ∪ J).card + u
    rw [h _ (by omega), h _ (by omega), valid.growth (a+u) (by omega),
      valid.growth (a+0) (by omega)]
    omega
  · intro u hu
    change u ≤ l at hu
    exact disjoint_union_left.mpr
      ⟨disjoint_of_subset_right w.pool (valid.apart (a+u) (by omega)), w.apart⟩
  · intro u hu
    change u < l at hu
    exact valid.changes (a+u) (by omega)

theorem lift_choice (w : P.Window a l b J B) (ok : (P.cut a l b J B).Legal i C) :
    P.Legal (a+i) (J ∪ C) := by
  change i ≤ l ∧ C ⊆ B ∧ C.card+i = b at ok
  have stop := w.stops
  have count := w.count
  refine ⟨by omega, union_subset w.freeze (ok.2.1.trans w.pool), ?_⟩
  rw [card_union_of_disjoint (disjoint_of_subset_right ok.2.1 w.apart)]
  omega

theorem lift_row (P : Chain α) (a l b : ℕ) (J B : Finset α) (i : ℕ) (C : Finset α) :
    (P.cut a l b J B).row i C = P.row (a+i) (J ∪ C) := by
  simp only [row,cut,union_assoc]

theorem hits_mono (G : Finset α) (h : C ⊆ D) : hits G C ≤ hits G D :=
  card_le_card (inter_subset_inter_left h)

theorem hits_union (G : Finset α) (h : Disjoint C D) :
    hits G (C ∪ D) = hits G C + hits G D := by
  unfold hits
  rw [inter_union_distrib_left, card_union_of_disjoint]
  exact disjoint_of_subset_left inter_subset_right
    (disjoint_of_subset_right inter_subset_right h)

theorem cut_hits (valid : P.Valid) (w : P.Window a l b J B)
    (ok : (P.cut a l b J B).Legal i C) (G : Finset α) :
    hits G ((P.cut a l b J B).row i C) =
      hits G (P.fixed (a+i)) + hits G J + hits G C := by
  have old := lift_choice w ok
  rw [lift_row, row, hits_union G (disjoint_of_subset_right old.2.1
    (valid.apart (a+i) old.1)), hits_union G (disjoint_of_subset_right ok.2.1 w.apart),
    add_assoc]

variable [Fintype α]

theorem hits_parts (G S : Finset α) : hits G S + hits Gᶜ S = S.card := by
  simpa only [hits, sdiff_eq_inter_compl, inter_comm] using card_inter_add_card_sdiff S G

theorem range_hits (valid : P.Valid) (hi : i+j ≤ P.L) (G : Finset α) :
    hits G (P.fixed i) ≤ hits G (P.fixed (i+j)) ∧
    hits G (P.fixed (i+j)) ≤ hits G (P.fixed i) + j := by
  have sub := valid.nested i (i+j) (by omega) hi
  have h := hits_mono Gᶜ sub
  have a := hits_parts G (P.fixed i)
  have b := hits_parts G (P.fixed (i+j))
  rw [valid.growth i (by omega)] at a
  rw [valid.growth (i+j) hi] at b
  exact ⟨hits_mono G sub, by omega⟩

end Chain
end QuotaTree
