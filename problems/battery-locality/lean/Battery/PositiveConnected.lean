import Battery.PositiveTree
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Local-load bound for connected words

A word covering i admits a parent map with root covering i.  All maps of the m
positions into themselves number m^m.  For a rooted map the load at its root is at
most one and at each other vertex at most k.  No bound on the number of labels,
the site dimension or the number of positions carrying the same label is used.
-/

noncomputable section
open Finset
open scoped Classical

namespace Battery.Positive

variable {ι J L : Type*} [Fintype J] [DecidableEq ι]

/-- The normalized finite interaction assumptions, with labels allowed to repeat a support. -/
structure LocalLoad (U : J → Finset ι) (a : J → ℝ) (k : ℝ) : Prop where
  locality : 1 ≤ k
  card : ∀ j, ((U j).card : ℝ) ≤ k
  nonneg : ∀ j, 0 ≤ a j
  site : ∀ i, (∑ j with i ∈ U j, a j) ≤ 1

variable {U : J → Finset ι} {a : J → ℝ} {k : ℝ}

theorem LocalLoad.kpos (h : LocalLoad U a k) : 0 < k := lt_of_lt_of_le zero_lt_one h.locality

theorem LocalLoad.overlap (h : LocalLoad U a k) (T : Finset ι) :
    (∑ j, if ¬Disjoint T (U j) then a j else 0) ≤ (T.card : ℝ) := by
  have hn : ∀ j i, 0 ≤ (if i ∈ U j then a j else 0) := by
    intro j i
    split
    · exact h.nonneg _
    · exact le_rfl
  calc
    _ ≤ ∑ j, ∑ i ∈ T, if i ∈ U j then a j else 0 := by
      refine sum_le_sum fun j _ => ?_
      split
      · rename_i hd
        obtain ⟨i, hit, hij⟩ := not_disjoint_iff.mp hd
        have high := single_le_sum (f := fun x => if x ∈ U j then a j else 0)
          (fun x _ => hn j x) hit
        simpa only [if_pos hij] using high
      · exact sum_nonneg (fun x _ => hn j x)
    _ = ∑ i ∈ T, ∑ j, if i ∈ U j then a j else 0 := sum_comm
    _ ≤ ∑ _ ∈ T, (1 : ℝ) := sum_le_sum fun i _ => by rw [← sum_filter]; exact h.site i
    _ = _ := by simp

variable [Fintype L]

/-- Site union of a word. -/
def wordSupport (U : J → Finset ι) (w : L → J) : Finset ι :=
  univ.biUnion fun x => U (w x)

theorem LocalLoad.wordSupport_card (h : LocalLoad U a k) (w : L → J) :
    ((wordSupport U w).card : ℝ) ≤ (Fintype.card L : ℝ) * k := by
  calc
    _ ≤ ((∑ x, (U (w x)).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ = ∑ x, ((U (w x)).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _ : L, k := sum_le_sum fun x _ => h.card _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

variable [DecidableEq L]

private def edgeWeight (U : J → Finset ι) (a : J → ℝ) (i : ι)
    (p : L → L) (x : L) (w : L → J) : ℝ :=
  if p x = x then
    if i ∈ U (w x) then a (w x) else 0
  else
    if ¬Disjoint (U (w (p x))) (U (w x)) then a (w x) else 0

omit [Fintype L] in
private theorem edgeWeight_nonneg (h : LocalLoad U a k) (i : ι)
    (p : L → L) (x : L) (w : L → J) : 0 ≤ edgeWeight U a i p x w := by
  unfold edgeWeight
  split_ifs <;> first | exact h.nonneg _ | exact le_rfl

private theorem edge_sum (h : LocalLoad U a k) (i : ι) {p : L → L} {r : L}
    (hp : RootedAt p r) :
    (∑ w : L → J, ∏ x, edgeWeight U a i p x w) ≤ k ^ (Fintype.card L - 1) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · haveI : IsEmpty (L → J) := ⟨fun w => isEmptyElim (w r)⟩
    rw [Fintype.sum_empty]
    exact pow_nonneg h.kpos.le _
  obtain ⟨hpr, d, hd⟩ := hp
  let b (x : L) : ℝ := if x = r then 1 else k
  have hne : ∀ x, x ≠ r → p x ≠ x := by
    intro x hxr he
    have ht := hd x hxr
    rw [he] at ht
    exact (lt_irrefl _) ht
  calc
    _ ≤ ∏ x, b x := by
      refine sum_prod_of_rank (edgeWeight U a i p) b d (edgeWeight_nonneg h i p) ?_ ?_ ?_
      · intro x
        unfold b
        split
        · exact zero_le_one
        · exact h.kpos.le
      · intro x w
        by_cases hx : x = r
        · subst x
          simp only [edgeWeight, b, hpr, if_true, Function.update_self]
          rw [← sum_filter]
          exact h.site i
        · simp only [edgeWeight, b, if_neg (hne x hx), if_neg hx, Function.update_self,
            Function.update_of_ne (hne x hx)]
          exact (h.overlap _).trans (h.card _)
      · intro x y hxy hdy w j
        have hpy : p x ≠ y := by
          by_cases hx : x = r
          · subst x; rw [hpr]; exact hxy
          · intro he
            have ht := hd x hx
            rw [he] at ht
            exact not_lt_of_ge hdy ht
        simp only [edgeWeight, Function.update_of_ne hxy, Function.update_of_ne hpy]
    _ = _ := by
      rw [← mul_prod_erase univ b (mem_univ r)]
      have hbr : b r = 1 := if_pos rfl
      rw [hbr, one_mul]
      calc
        _ = ∏ _ ∈ univ.erase r, k :=
          prod_congr rfl fun x hx => if_neg (mem_erase.mp hx).1
        _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ r), card_univ]

/-- Rooted connected-word estimate.  The elementary bound m^m is sufficient
because m^m / m! is a single term in the Taylor expansion of exp m. -/
theorem LocalLoad.connected_bound (h : LocalLoad U a k) (i : ι) (L : Type*) [Fintype L]
    [DecidableEq L] :
    (∑ w : L → J with Connected U w ∧ i ∈ wordSupport U w, ∏ x, a (w x)) ≤
      (Fintype.card L : ℝ) ^ Fintype.card L * k ^ (Fintype.card L - 1) := by
  let B (p : L → L) (w : L → J) : ℝ :=
    if ∃ r, RootedAt p r then ∏ x, edgeWeight U a i p x w else 0
  have hn : ∀ p w, 0 ≤ B p w := by
    intro p w
    unfold B
    split
    · exact prod_nonneg fun x _ => edgeWeight_nonneg h i p x w
    · exact le_rfl
  rw [sum_filter]
  calc
    _ ≤ ∑ w : L → J, ∑ p : L → L, B p w := by
      refine sum_le_sum fun w _ => ?_
      split
      · rename_i hw
        obtain ⟨r, -, hir⟩ := mem_biUnion.mp hw.2
        obtain ⟨p, hp, hov⟩ := hw.1.spanning r
        refine le_trans ?_ (single_le_sum (f := fun p => B p w) (fun p _ => hn p w) (mem_univ p))
        unfold B
        simp only [if_pos (show ∃ r, RootedAt p r from ⟨r, hp⟩)]
        apply le_of_eq
        refine prod_congr rfl fun x _ => ?_
        by_cases hx : x = r
        · subst x
          rw [edgeWeight, if_pos hp.1, if_pos hir]
        · have hne : p x ≠ x := by
            intro he
            obtain ⟨d, hd⟩ := hp.2
            have ht := hd x hx
            rw [he] at ht
            exact (lt_irrefl _) ht
          rw [edgeWeight, if_neg hne, if_pos (hov x hx)]
      · exact sum_nonneg fun p _ => hn p w
    _ = ∑ p : L → L, ∑ w : L → J, B p w := sum_comm
    _ ≤ ∑ _ : L → L, k ^ (Fintype.card L - 1) := by
      refine sum_le_sum fun p _ => ?_
      by_cases hp : ∃ r, RootedAt p r
      · simp only [B, if_pos hp]
        exact edge_sum h i hp.choose_spec
      · simp only [B, if_neg hp, sum_const_zero]
        exact pow_nonneg h.kpos.le _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Nat.cast_pow]

end Battery.Positive
