import Battery.CyclePauli

/-! The wraparound edge must have a different owner from the preceding edge.
This is precisely where we require at least three vertices. -/

noncomputable section

namespace Battery.Cycle

open Witness (Edge)

variable {ι : Type} [LinearOrder ι]

def link (i j : ι) (h : i ≠ j) : Edge ι :=
  if ht : i < j then ⟨(i,j), ht⟩ else ⟨(j,i), lt_of_le_of_ne (not_lt.mp ht) h.symm⟩

theorem endpoints (i j : ι) (h : i ≠ j) :
    (link i j h).val = (i,j) ∨ (link i j h).val = (j,i) := by
  unfold link
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

def successor (k : ℕ) (i : Fin (k+1)) : Fin (k+1) :=
  if h : i.val < k then ⟨i.val+1, Nat.succ_lt_succ h⟩ else ⟨0, Nat.zero_lt_succ k⟩

theorem successor_spec (k : ℕ) (i : Fin (k+1)) :
    (i.val < k ∧ (successor k i).val = i.val + 1) ∨
    (i.val = k ∧ (successor k i).val = 0) := by
  unfold successor
  split
  · exact Or.inl ⟨‹_›, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

theorem no_loop {k : ℕ} (hk : 2 ≤ k) (i : Fin (k+1)) : i ≠ successor k i := by
  have h := successor_spec k i
  omega

theorem no_return {k : ℕ} (hk : 2 ≤ k) (i : Fin (k+1)) :
    i ≠ successor k (successor k i) := by
  have h := successor_spec k i
  have h' := successor_spec k (successor k i)
  omega

def cycle (k : ℕ) (hk : 2 ≤ k) : Assignment (Fin (k+1)) where
  edge i := link i (successor k i) (no_loop hk i)
  incident i := by
    rcases endpoints i _ (no_loop hk i) with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.snd h)
  distinct := by
    intro i j hij
    have he : (link i _ (no_loop hk i)).val = (link j _ (no_loop hk j)).val :=
      congrArg Subtype.val hij
    rcases endpoints i _ (no_loop hk i) with hi | hi <;>
      rcases endpoints j _ (no_loop hk j) with hj | hj <;>
      rw [hi, hj, Prod.mk.injEq] at he
    · exact he.1
    · exact (no_return hk i (he.1.trans (congrArg (successor k) he.2.symm))).elim
    · exact (no_return hk i (he.2.trans (congrArg (successor k) he.1.symm))).elim
    · exact he.2

end Battery.Cycle
