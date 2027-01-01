import TreeBound

/-!
# A weight instance with unrestricted choice of the individual labels

A positive label contributes one and a negative label contributes minus one.
All other labels have weight zero. Rows of size m must return true exactly
when their sum is at least one. The order on each group used by the proof
does not affect the premise on a tree.
-/

noncomputable section
open Finset
namespace QuotaTree
variable {α : Type*} [DecidableEq α]

/-- Deterministically select n labels from T when possible, using one
fixed enumeration for all choices of n. -/
def initial (T : Finset α) (n : ℕ) : Finset α :=
  if h : n ≤ T.card then
    univ.image (fun i : Fin n => (T.equivFin.symm (i.castLE h)).val)
  else T

theorem initial_sub (T : Finset α) (n : ℕ) : initial T n ⊆ T := by
  unfold initial
  split
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact Subtype.property _
  · exact Subset.refl _

theorem initial_card (T : Finset α) {n : ℕ} (h : n ≤ T.card) :
    (initial T n).card = n := by
  rw [initial, dif_pos h, card_image_of_injOn]
  · simp
  · intro i _ j _ he
    have e : i.castLE h = j.castLE h := T.equivFin.symm.injective (Subtype.ext he)
    exact Fin.ext (congrArg (fun v : Fin T.card => v.val) e)

theorem initial_mono (T : Finset α) {n m : ℕ} (h : n ≤ m) (hb : m ≤ T.card) :
    initial T n ⊆ initial T m := by
  rw [initial, initial, dif_pos (h.trans hb), dif_pos hb]
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨i.castLE h, mem_univ _, rfl⟩

theorem hits_all {G S : Finset α} (sub : S ⊆ G) : hits G S = S.card := by
  rw [hits, inter_eq_right.mpr sub]

theorem hits_none {G S : Finset α} (dis : Disjoint G S) : hits G S = 0 := by
  rw [hits, card_eq_zero]
  ext x
  simp only [mem_inter, not_mem_empty, iff_false]
  exact fun h => disjoint_left.mp dis h.1 h.2

theorem hits_sum (G S : Finset α) :
    (hits G S : ℤ) = ∑ i ∈ S, if i ∈ G then (1 : ℤ) else 0 := by
  have e : G ∩ S = S.filter fun i => i ∈ G := by ext x; simp [and_comm]
  rw [hits, e, ← sum_filter]
  simp

/-- The sets of nonzero labels. -/
structure Signs (α : Type*) where
  pos : Finset α
  neg : Finset α
  dis : Disjoint pos neg

namespace Signs

def active (w : Signs α) := w.pos ∪ w.neg

def weight (w : Signs α) (x : α) : ℤ :=
  (if x ∈ w.pos then 1 else 0) - (if x ∈ w.neg then 1 else 0)

def test (w : Signs α) (S : Finset α) : Bool := decide (1 ≤ ∑ x ∈ S, w.weight x)

def Decides (w : Signs α) (m : ℕ) (t : Tree α) : Prop :=
  ∀ S : Finset α, S.card = m → t.run S = w.test S

/-- The union of the first ceil(j/2) positive and floor(j/2) negative labels. -/
def marked (w : Signs α) (j : ℕ) :=
  initial w.pos ((j+1)/2) ∪ initial w.neg (j/2)

variable (w : Signs α) {m r j : ℕ}

theorem test_eq (S : Finset α) :
    w.test S = decide (hits w.neg S < hits w.pos S) := by
  have e : (∑ x ∈ S, w.weight x) = (hits w.pos S : ℤ) - hits w.neg S := by
    rw [hits_sum, hits_sum, ← sum_sub_distrib]
    rfl
  unfold test
  simp only [decide_eq_decide, e]
  omega

theorem active_count (S : Finset α) :
    hits w.active S = hits w.pos S + hits w.neg S := by
  have h := Chain.hits_union S w.dis
  simpa only [hits,active,inter_comm] using h

theorem active_card : w.active.card = w.pos.card + w.neg.card :=
  card_union_of_disjoint w.dis

theorem marked_sub (j : ℕ) : w.marked j ⊆ w.active :=
  union_subset_union (initial_sub _ _) (initial_sub _ _)

theorem apart_prefixes (j : ℕ) :
    Disjoint (initial w.pos ((j+1)/2)) (initial w.neg (j/2)) :=
  disjoint_of_subset_left (initial_sub _ _) (disjoint_of_subset_right (initial_sub _ _) w.dis)

theorem marked_counts (hp : w.pos.card = r+1) (hn : w.neg.card = r) (h : j ≤ 2*r+1) :
    hits w.pos (w.marked j) = (j+1)/2 ∧ hits w.neg (w.marked j) = j/2 := by
  have a : (j+1)/2 ≤ w.pos.card := by omega
  have b : j/2 ≤ w.neg.card := by omega
  unfold marked
  rw [Chain.hits_union w.pos (w.apart_prefixes _), Chain.hits_union w.neg (w.apart_prefixes _),
    hits_all (initial_sub w.pos _), hits_all (initial_sub w.neg _),
    hits_none (disjoint_of_subset_right (initial_sub w.neg _) w.dis),
    hits_none (disjoint_of_subset_right (initial_sub w.pos _) w.dis.symm),
    initial_card _ a, initial_card _ b, add_zero, zero_add]
  exact ⟨rfl,rfl⟩

theorem marked_card (hp : w.pos.card = r+1) (hn : w.neg.card = r) (h : j ≤ 2*r+1) :
    (w.marked j).card = j := by
  obtain ⟨a,b⟩ := w.marked_counts hp hn h
  rw [← hits_all (w.marked_sub j), active_count, a, b]
  omega

theorem marked_mono (hp : w.pos.card = r+1) (hn : w.neg.card = r)
    {i : ℕ} (le : i ≤ j) (h : j ≤ 2*r+1) : w.marked i ⊆ w.marked j := by
  unfold marked
  exact union_subset_union (initial_mono _ (by omega) (by omega))
    (initial_mono _ (by omega) (by omega))

variable [Fintype α]

/-- Start at the first feasible number of nonzero labels. A zero label
can then be replaced on each step until the last feasible count. -/
def family (w : Signs α) (m e : ℕ) : Chain α where
  L := min e (2*m-e)
  k := min m (2*m-e)
  fixed i := w.marked (e-m+i)
  pool := w.activeᶜ
  answer i := decide ((e-m+i)/2 < (e-m+i+1)/2)

theorem family_valid (size : Fintype.card α = 2*m)
    (hp : w.pos.card = r+1) (hn : w.neg.card = r) :
    (w.family m (2*r+1)).Valid := by
  have full : w.active.card = 2*r+1 := by rw [active_card,hp,hn]; omega
  have amt := card_le_univ w.active
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [family]
    omega
  · simp only [family,card_compl,full,size]
    omega
  · intro i j le stop
    simp only [family] at stop ⊢
    exact w.marked_mono hp hn (by omega) (by omega)
  · intro i stop
    simp only [family] at stop ⊢
    rw [w.marked_card hp hn (by omega), w.marked_card hp hn (by omega)]
    omega
  · intro i _
    exact disjoint_of_subset_left (w.marked_sub _) disjoint_compl_right
  · intro i _
    simp only [family, ne_eq, decide_eq_decide]
    omega

theorem family_solved (size : Fintype.card α = 2*m)
    (hp : w.pos.card = r+1) (hn : w.neg.card = r)
    (t : Tree α) (ht : w.Decides m t) : (w.family m (2*r+1)).Solved t := by
  intro i C ok
  have valid := w.family_valid size hp hn
  have card := Chain.row_size valid ok
  have full : w.active.card = 2*r+1 := by rw [active_card,hp,hn]; omega
  have amt := card_le_univ w.active
  have row : ((w.family m (2*r+1)).row i C).card = m := by
    rw [card]
    simp only [family]
    rw [w.marked_card hp hn (by omega)]
    omega
  rw [ht _ row, w.test_eq]
  have dis := disjoint_of_subset_right ok.2.1 (valid.apart i ok.1)
  have off : Disjoint w.active C := disjoint_of_subset_right ok.2.1 disjoint_compl_right
  have zeros := hits_none off
  rw [active_count] at zeros
  have h := ok.1
  simp only [family] at h
  obtain ⟨a,b⟩ := w.marked_counts hp hn
    (by omega : 2*r+1-m+i ≤ 2*r+1)
  unfold Chain.row
  rw [Chain.hits_union w.neg dis, Chain.hits_union w.pos dis,
    show hits w.neg C = 0 by omega, show hits w.pos C = 0 by omega,add_zero,add_zero]
  simp only [family, a, b]

/-- General signed lower bound including the range with fewer zeros. -/
theorem lower (size : Fintype.card α = 2*m)
    (hp : w.pos.card = r+1) (hn : w.neg.card = r) (t : Tree α) (ht : w.Decides m t) :
    min (2*r+1) (2*m-(2*r+1)) + 1 ≤ t.leaves ∧
    min (2*r+1) (2*m-(2*r+1)) + 1 ≤ 2^t.depth :=
  t.chain_bound _ (w.family_valid size hp hn) (w.family_solved size hp hn t ht)

/-- When the nonzero labels all fit in one row the lower bound is 2r+2. -/
theorem lower_room (size : Fintype.card α = 2*m) (hp : w.pos.card = r+1)
    (hn : w.neg.card = r) (room : 2*r+1 ≤ m) (t : Tree α) (ht : w.Decides m t) :
    2*r+2 ≤ t.leaves ∧ 2*r+2 ≤ 2^t.depth := by
  have h := w.lower size hp hn t ht
  rw [min_eq_left (by omega)] at h
  exact h

end Signs
end QuotaTree
