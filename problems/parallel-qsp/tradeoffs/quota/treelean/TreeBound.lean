import QuotaTree

/-!
# Structural lower bound for adaptive questions

Choose a pool of s labels, where s is the smaller child leaf count.
Fix these labels in or out for the larger child's problem. A single
row diverted to the smaller child forces a complete problem of length s
in that child. Thus all of the larger problem reaches the larger child.
-/

open Finset
namespace QuotaTree
variable {α : Type*} [DecidableEq α] [Fintype α]

namespace Chain

/-- Reserve s labels, all in the group or all outside it. The larger
problem has length L-s. Its offset and frozen set record the two cases. -/
structure Reserve (P : Chain α) (G : Finset α) (s a : ℕ) (J D : Finset α) : Prop where
  half : 2*s ≤ P.L
  sub : D ⊆ P.pool
  amount : D.card = s
  larger : P.Window a (P.L-s) (P.k-s) J (P.pool \ D)
  direction : (a = 0 ∧ J = D ∧ D ⊆ G) ∨ (a = s ∧ J = ∅ ∧ D ⊆ Gᶜ)

variable {P : Chain α} {G J D C Z : Finset α} {s a i j : ℕ}

theorem make_reserve (valid : P.Valid) (G : Finset α) (half : 2*s ≤ P.L) :
    ∃ a J D, P.Reserve G s a J D := by
  have he := valid.enough
  have hr := valid.room
  have room (D : Finset α) (sub : D ⊆ P.pool) (amount : D.card = s) :
      P.k-s ≤ (P.pool \ D).card := by
    have h := card_inter_add_card_sdiff P.pool D
    rw [inter_eq_right.mpr sub] at h
    omega
  by_cases inside : s ≤ hits G P.pool
  · obtain ⟨D, sub, amount⟩ := choice inside
    have pool := sub.trans inter_subset_right
    have test := sub.trans inter_subset_left
    refine ⟨0, D, D, half, pool, amount, ?_, Or.inl ⟨rfl,rfl,test⟩⟩
    exact ⟨by omega, by omega, room D pool amount, pool,
      sdiff_subset, disjoint_sdiff, by omega⟩
  · have outside : s ≤ hits Gᶜ P.pool := by
      have := hits_parts G P.pool
      omega
    obtain ⟨D, sub, amount⟩ := choice outside
    have pool := sub.trans inter_subset_right
    have test := sub.trans inter_subset_left
    refine ⟨s, ∅, D, half, pool, amount, ?_, Or.inr ⟨rfl,rfl,test⟩⟩
    exact ⟨by omega, by omega, room D pool amount, empty_subset _,
      sdiff_subset, by simp, by simp; omega⟩

/-- A row in the larger problem opens a second window with C now fixed
and D as a free pool. Its first index is i in either case. -/
theorem smaller_window (valid : P.Valid) (r : P.Reserve G s a J D)
    (ok : (P.cut a (P.L-s) (P.k-s) J (P.pool \ D)).Legal i C) :
    P.Window i s s C D := by
  change i ≤ P.L-s ∧ C ⊆ P.pool \ D ∧ C.card+i = P.k-s at ok
  have h := r.half
  have he := valid.enough
  refine ⟨by omega, le_rfl, r.amount.ge, ok.2.1.trans sdiff_subset, r.sub, ?_, by omega⟩
  exact disjoint_of_subset_left ok.2.1 disjoint_sdiff.symm

/-- Every row in the smaller window has at most the queried count of
the single row of the larger problem that opened that window. -/
theorem no_increase (valid : P.Valid) (r : P.Reserve G s a J D)
    (ok : (P.cut a (P.L-s) (P.k-s) J (P.pool \ D)).Legal i C)
    (little : (P.cut i s s C D).Legal j Z) :
    hits G (P.row (i+j) (C ∪ Z)) ≤ hits G (P.row (a+i) (J ∪ C)) := by
  have w := smaller_window valid r ok
  have l := cut_hits valid w little G
  have h := cut_hits valid r.larger ok G
  rw [lift_row] at l h
  rw [l,h]
  change j ≤ s ∧ Z ⊆ D ∧ Z.card+j = s at little
  have stop := w.stops
  rcases r.direction with ⟨z,e,inside⟩ | ⟨z,e,outside⟩
  · have q : hits G D = s := by rw [hits, inter_eq_right.mpr inside, r.amount]
    have u : hits G Z ≤ Z.card := card_le_card inter_subset_right
    have bound := (range_hits (i := i) (j := j) valid (by omega) G).2
    rw [z,e,q,zero_add]
    omega
  · have q : hits G Z = 0 := by
      apply card_eq_zero.mpr
      ext x
      simp only [mem_inter, not_mem_empty, iff_false]
      rintro ⟨g,f⟩
      exact mem_compl.mp (outside (little.2.1 f)) g
    have b := hits_mono G (valid.nested (i+j) (s+i) (by omega) (by omega))
    have zero : hits G ∅ = 0 := by simp [hits]
    rw [z,e,q,zero]
    omega

end Chain

namespace Tree
open Chain

/-- The lower bound at one tree, quantified over every allowed chain. -/
def Sound (t : Tree α) : Prop :=
  ∀ P : Chain α, P.Valid → P.Solved t → P.L+1 ≤ t.leaves

/-- Routing to the smaller child is downward closed in a suitable group
count among rows of equal size. Complementing the group reverses the order. -/
def Down (G : Finset α) (test : Finset α → Prop) : Prop :=
  ∀ S R : Finset α, S.card = R.card → hits G R ≤ hits G S → test S → test R

theorem join (P : Chain α) (valid : P.Valid) (G : Finset α) (test : Finset α → Prop)
    {small big : Tree α} (first : small.Sound) (second : big.Sound)
    (order : small.leaves ≤ big.leaves) (down : Down G test)
    (yes : ∀ i C, P.Legal i C → test (P.row i C) → small.run (P.row i C) = P.answer i)
    (no : ∀ i C, P.Legal i C → ¬ test (P.row i C) → big.run (P.row i C) = P.answer i) :
    P.L+1 ≤ small.leaves + big.leaves := by
  by_contra! total
  let s := small.leaves
  have half : 2*s ≤ P.L := by unfold s; omega
  obtain ⟨a,J,D,r⟩ := make_reserve valid G half
  let large := P.cut a (P.L-s) (P.k-s) J (P.pool \ D)
  have solves : large.Solved big := by
    intro i C ok
    have old := lift_choice r.larger ok
    change big.run ((P.cut a (P.L-s) (P.k-s) J (P.pool \ D)).row i C) = P.answer (a+i)
    rw [lift_row]
    apply no _ _ old
    intro diverted
    have w := smaller_window valid r ok
    have forced : (P.cut i s s C D).Solved small := by
      intro j Z little
      have pre := lift_choice w little
      rw [lift_row]
      exact yes _ _ pre (down _ _ ((row_size valid old).trans (row_size valid pre).symm)
        (no_increase valid r ok little) diverted)
    have impossible : s+1 ≤ s := first _ (cut_valid valid w) forced
    omega
  have h : P.L-s+1 ≤ big.leaves := second _ (cut_valid valid r.larger) solves
  unfold s at h
  omega

theorem sound (t : Tree α) : t.Sound := by
  induction t with
  | leaf b =>
    intro P valid solves
    change P.L+1 ≤ 1
    by_contra! fail
    obtain ⟨C,hC⟩ := live valid (i := 0) (by omega)
    obtain ⟨D,hD⟩ := live valid (i := 1) (by omega)
    have z : b = P.answer 0 := solves 0 C hC
    have o : b = P.answer 1 := solves 1 D hD
    exact valid.changes 0 (by omega) (z.symm.trans o)
  | ask G d low high leftIh rightIh =>
    intro P valid solves
    change P.L+1 ≤ low.leaves + high.leaves
    by_cases h : low.leaves ≤ high.leaves
    · refine join P valid G (fun S => hits G S ≤ d) leftIh rightIh h
        (fun _ _ _ le q => le.trans q) ?_ ?_
      · intro i C ok yes
        simpa only [run, if_pos yes] using solves i C ok
      · intro i C ok no
        simpa only [run, if_neg no] using solves i C ok
    · rw [Nat.add_comm low.leaves high.leaves]
      refine join P valid Gᶜ (fun S => ¬ hits G S ≤ d) rightIh leftIh
        (le_of_not_ge h) ?_ ?_ ?_
      · intro S R same le big
        have hS := hits_parts G S
        have hR := hits_parts G R
        omega
      · intro i C ok yes
        simpa only [run, if_neg yes] using solves i C ok
      · intro i C ok no
        have le := not_not.mp no
        simpa only [run, if_pos le] using solves i C ok

/-- The leaf and depth lower bounds for a promised chain. -/
theorem chain_bound (t : Tree α) (P : Chain α) (valid : P.Valid) (ok : P.Solved t) :
    P.L+1 ≤ t.leaves ∧ P.L+1 ≤ 2^t.depth := by
  have h := t.sound P valid ok
  exact ⟨h,h.trans t.count_by_depth⟩

end Tree
end QuotaTree
