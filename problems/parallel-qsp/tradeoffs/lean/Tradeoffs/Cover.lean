import Tradeoffs.Charging

/-! Exact-cover lower certificates. Prices and row multipliers can be
arbitrary real numbers satisfying the local inequalities. The optional
exemptions are reference partitions, never other completions. -/

noncomputable section
open Finset

namespace Tradeoffs

variable {α ι : Type} [DecidableEq α]

/-- Branch at an object. The terminal suppression applies only when
all selected rows so far belong to one common reference. -/
inductive Cut (valid : Finset α → Prop) (cost : Finset α → ℝ)
    (ref : ι → Finset (Finset α)) : Finset α → ℝ → (ι → Prop) → Prop
  | unit {s : Finset α} {b : ℝ} {same : ι → Prop} (h : b ≤ 1) : Cut valid cost ref s b same
  | done {b : ℝ} {same : ι → Prop} (h : ∃ t, same t) : Cut valid cost ref ∅ b same
  | split {s : Finset α} {b : ℝ} {same : ι → Prop} (i : α) (hi : i ∈ s)
      (next : Finset α → ℝ)
      (edge : ∀ A, valid A → A ⊆ s → i ∈ A → b ≤ cost A * next A)
      (child : ∀ A, valid A → A ⊆ s → i ∈ A →
        Cut valid cost ref (s \ A) (next A) (fun t => same t ∧ A ∈ ref t)) :
      Cut valid cost ref s b same

variable {valid : Finset α → Prop} {cost : Finset α → ℝ} {ref : ι → Finset (Finset α)}

theorem cut_bound {s : Finset α} {b : ℝ} {same : ι → Prop}
    (proof : Cut valid cost ref s b same)
    (localLB : ∀ A, valid A → 1 ≤ cost A)
    (rows : Finset (Finset α))
    (eligible : ∀ A ∈ rows, valid A ∧ A.Nonempty)
    (disj : (↑rows : Set (Finset α)).PairwiseDisjoint id)
    (cover : rows.biUnion id = s)
    (different : ∀ t, ¬(same t ∧ rows ⊆ ref t)) :
    b ≤ ∏ A ∈ rows, cost A := by
  induction proof generalizing rows with
  | unit h =>
    apply h.trans
    calc
      (1:ℝ) = ∏ _A ∈ rows, (1:ℝ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one)
        (fun A hA => localLB A (eligible A hA).1)
  | done h =>
    exfalso
    obtain ⟨t, ht⟩ := h
    apply different t
    refine ⟨ht, ?_⟩
    intro A hA
    obtain ⟨i, hi⟩ := (eligible A hA).2
    have bad : i ∈ rows.biUnion id := mem_biUnion.mpr ⟨A, hA, hi⟩
    rw [cover] at bad
    simp at bad
  | @split s b same i hi next edge child ih =>
    have hrow : i ∈ rows.biUnion id := by rw [cover]; exact hi
    obtain ⟨A, hA, hAi⟩ := mem_biUnion.mp hrow
    have good := (eligible A hA).1
    have sub : A ⊆ s := by
      intro x hx
      rw [← cover]
      exact mem_biUnion.mpr ⟨A, hA, hx⟩
    have rest : (rows.erase A).biUnion id = s \ A := by
      ext x
      constructor
      · intro hx
        obtain ⟨B, hB, hBx⟩ := mem_biUnion.mp hx
        obtain ⟨hne, hb⟩ := mem_erase.mp hB
        refine mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [← cover]
          exact mem_biUnion.mpr ⟨B, hb, hBx⟩
        · exact fun ha => disjoint_left.mp (disj hb hA hne) hBx ha
      · intro hx
        obtain ⟨hb, hn⟩ := mem_sdiff.mp hx
        rw [← cover] at hb
        obtain ⟨B, hB, hBx⟩ := mem_biUnion.mp hb
        have hne : B ≠ A := by
          rintro rfl
          exact hn hBx
        exact mem_biUnion.mpr ⟨B, mem_erase.mpr ⟨hne, hB⟩, hBx⟩
    have nd : ∀ t, ¬((same t ∧ A ∈ ref t) ∧ rows.erase A ⊆ ref t) := by
      rintro t ⟨⟨prior, sel⟩, tail⟩
      apply different t
      refine ⟨prior, ?_⟩
      intro B hB
      by_cases e : B = A
      · exact e.symm ▸ sel
      · exact tail (mem_erase.mpr ⟨e, hB⟩)
    have low := ih A good sub hAi (rows.erase A)
      (fun B hB => eligible B (mem_of_mem_erase hB))
      (disj.subset (by exact fun _ h => mem_of_mem_erase h)) rest nd
    rw [← mul_prod_erase _ _ hA]
    exact (edge _ good sub hAi).trans
      (mul_le_mul_of_nonneg_left low (zero_le_one.trans (localLB A good)))

/-- Prices charge each covered object once. A unit leaf gives the
unbranched fractional bound. Other leaves improve it by a multiplier. -/
theorem cover_prices {s : Finset α} {b : ℝ} {same : ι → Prop}
    (proof : Cut valid cost ref s b same)
    (localLB : ∀ A, valid A → 1 ≤ cost A)
    (rows : Finset (Finset α))
    (eligible : ∀ A ∈ rows, valid A ∧ A.Nonempty)
    (disj : (↑rows : Set (Finset α)).PairwiseDisjoint id)
    (cover : rows.biUnion id = s)
    (different : ∀ t, ¬(same t ∧ rows ⊆ ref t))
    (p : α → ℝ) (pos : ∀ i, 0 ≤ p i)
    (F : Finset α → ℝ)
    (probe : ∀ A, valid A → cost A * ∏ i ∈ A, p i ≤ F A) :
    b * ∏ i ∈ s, p i ≤ ∏ A ∈ rows, F A := by
  have low := cut_bound proof localLB rows eligible disj cover different
  refine (mul_le_mul_of_nonneg_right low (prod_nonneg fun i _ => pos i)).trans ?_
  rw [← cover, prod_biUnion disj, ← prod_mul_distrib]
  apply prod_le_prod
  · intro A hA
    exact mul_nonneg (zero_le_one.trans (localLB A (eligible A hA).1))
      (prod_nonneg fun i _ => pos i)
  · exact fun A hA => probe A (eligible A hA).1

/-- Integer subset-row cuts for arbitrary disjoint rows. -/
theorem subset_row (rows : Finset (Finset α))
    (disj : (↑rows : Set (Finset α)).PairwiseDisjoint id) (U : Finset α) :
    ∑ A ∈ rows, (A ∩ U).card / 2 ≤ U.card / 2 := by
  have hd : (↑rows : Set (Finset α)).PairwiseDisjoint (fun A => A ∩ U) := by
    intro A hA B hB ne
    exact (disj hA hB ne).mono (inter_subset_left) (inter_subset_left)
  have sub : rows.biUnion (fun A => A ∩ U) ⊆ U := by
    intro i hi
    obtain ⟨A, _, hai⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp hai).2
  have h := card_le_card sub
  rw [card_biUnion hd] at h
  refine (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_
  rw [sum_mul]
  exact (sum_le_sum fun A _ => Nat.div_mul_le_self (A ∩ U).card 2).trans h

/-- Penalized row prices for a collection of subset-row cuts. -/
theorem subset_prices {s : Finset α} {b : ℝ} {same : ι → Prop}
    (proof : Cut valid cost ref s b same)
    (localLB : ∀ A, valid A → 1 ≤ cost A)
    (rows : Finset (Finset α))
    (eligible : ∀ A ∈ rows, valid A ∧ A.Nonempty)
    (disj : (↑rows : Set (Finset α)).PairwiseDisjoint id)
    (cover : rows.biUnion id = s)
    (different : ∀ t, ¬(same t ∧ rows ⊆ ref t))
    (p : α → ℝ) (pos : ∀ i, 0 ≤ p i)
    {m : ℕ} (U : Fin m → Finset α) (y : Fin m → ℝ) (hy : ∀ j, y j ∈ Set.Icc (0:ℝ) 1)
    (F : Finset α → ℝ) (hb : 0 ≤ b)
    (probe : ∀ A, valid A →
      cost A * (∏ i ∈ A, p i) * (∏ j, y j ^ ((A ∩ U j).card / 2)) ≤ F A) :
    b * (∏ i ∈ s, p i) * (∏ j, y j ^ ((U j).card / 2)) ≤ ∏ A ∈ rows, F A := by
  have low := cut_bound proof localLB rows eligible disj cover different
  have price : b * (∏ i ∈ s, p i) ≤ ∏ A ∈ rows, cost A * ∏ i ∈ A, p i := by
    have bnd := mul_le_mul_of_nonneg_right low (prod_nonneg (s := s) (f := p) fun i _ => pos i)
    rw [← cover, prod_biUnion disj, ← prod_mul_distrib] at bnd
    rw [← cover, prod_biUnion disj]
    exact bnd
  have pen : (∏ j, y j ^ ((U j).card / 2)) ≤
      ∏ A ∈ rows, ∏ j, y j ^ ((A ∩ U j).card / 2) := by
    rw [prod_comm (s := rows)]
    apply prod_le_prod (fun j _ => pow_nonneg (hy j).1 _)
    intro j _
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one (hy j).1 (hy j).2 (subset_row rows disj (U j))
  have ph : 0 ≤ b * ∏ i ∈ s, p i := mul_nonneg hb (prod_nonneg fun i _ => pos i)
  refine (mul_le_mul price pen (prod_nonneg fun j _ => pow_nonneg (hy j).1 _) (ph.trans price)).trans ?_
  rw [← prod_mul_distrib]
  apply prod_le_prod
  · intro A hA
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (localLB A (eligible A hA).1))
      (prod_nonneg fun i _ => pos i)) (prod_nonneg fun j _ => pow_nonneg (hy j).1 _)
  · exact fun A hA => probe A (eligible A hA).1

end Tradeoffs
