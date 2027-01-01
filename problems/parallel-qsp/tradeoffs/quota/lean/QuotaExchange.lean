import QuotaNormal

/-!
# A strict cut cannot split tied probe ratios

The comparison uses cross products, including vanishing probe values.
An exchange at the class boundary gives a strict order for every pair
of labels on opposite sides of the quota group.
-/

noncomputable section
open Finset
namespace Quota
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {G S : Finset α} {i j : α} {m d : ℕ}

omit [Fintype α] in
theorem hits_insert_in (ig : i ∈ G) (ix : i ∉ S) :
    hits G (insert i S) = hits G S + 1 := by
  have cut : insert i S ∩ G = insert i (S ∩ G) := by
    ext x
    by_cases h : x = i
    · subst x
      simp [ig]
    · simp [h]
  rw [hits, hits, cut, card_insert_of_not_mem]
  exact fun h => ix (mem_inter.mp h).1

omit [Fintype α] in
theorem hits_insert_out (jg : j ∉ G) : hits G (insert j S) = hits G S := by
  have cut : insert j S ∩ G = S ∩ G := by
    ext x
    by_cases h : x = j
    · subst x
      simp [jg]
    · simp [h]
  rw [hits, hits, cut]

/-- Two rows differing by an arbitrary exchange across the cut can be
chosen at adjacent quota counts. -/
theorem edge_base (size : 2*m ≤ Fintype.card α)
    (group : G.card = 2*d+1) (hm : d < m) (ig : i ∈ G) (jg : j ∉ G) :
    ∃ A : Finset α, A.card+1 = m ∧ hits G A = d ∧ i ∉ A ∧ j ∉ A := by
  have ni : d ≤ (G.erase i).card := by rw [card_erase_of_mem ig]; omega
  have nj : m-d-1 ≤ (Gᶜ.erase j).card := by
    rw [card_erase_of_mem (mem_compl.mpr jg), card_compl]
    omega
  obtain ⟨E, es, ec⟩ := choose_count ni
  obtain ⟨F, fs, fc⟩ := choose_count nj
  have eg {x} (h : x ∈ E) : x ∈ G := (mem_erase.mp (es h)).2
  have fg {x} (h : x ∈ F) : x ∉ G := mem_compl.mp (mem_erase.mp (fs h)).2
  have dis : Disjoint E F := disjoint_left.mpr fun _ he hf => fg hf (eg he)
  have cut : (E ∪ F) ∩ G = E := by
    ext x
    constructor
    · intro h
      obtain ⟨hu, g⟩ := mem_inter.mp h
      exact (mem_union.mp hu).resolve_right fun f => fg f g
    · exact fun e => mem_inter.mpr ⟨mem_union.mpr (Or.inl e), eg e⟩
  refine ⟨E ∪ F, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint dis, ec, fc]
    omega
  · rw [hits, cut, ec]
  · intro h
    rcases mem_union.mp h with h|h
    · exact (mem_erase.mp (es h)).1 rfl
    · exact fg h ig
  · intro h
    rcases mem_union.mp h with h|h
    · exact jg (eg h)
    · exact (mem_erase.mp (fs h)).1 rfl

namespace Probes
variable {H p : ℝ} (P : Probes α H)

/-- Expose the two entries which change, leaving a common nonnegative
product. No cancellation by a possibly zero factor is required. -/
theorem factor_insert (ij : i ≠ j) (xi : i ∉ S) (xj : j ∉ S) :
    P.U (insert i S) = (P.l i * P.r j) *
      ((∏ t ∈ S, P.l t) * ∏ t ∈ (insert j (insert i S))ᶜ, P.r t) := by
  have h : (insert i S)ᶜ = insert j ((insert j (insert i S))ᶜ) := by
    ext x
    by_cases e : x = j
    · subst x
      simp [ij.symm, xj]
    · simp [e]
  have h' : j ∉ (insert j (insert i S))ᶜ := by simp
  unfold U
  rw [h, prod_insert xi, prod_insert h']
  ac_rfl

theorem exchange (ij : i ≠ j) (xi : i ∉ S) (xj : j ∉ S)
    (inc : P.U (insert i S) < P.U (insert j S)) :
    P.l i * P.r j < P.l j * P.r i := by
  rw [P.factor_insert ij xi xj, P.factor_insert ij.symm xj xi,
    insert_comm i j S] at inc
  by_contra! fail
  exact not_le_of_gt inc (mul_le_mul_of_nonneg_right fail
    (mul_nonneg (P.left_nonneg S) (P.right_nonneg _)))

/-- Every member of G precedes every nonmember in the strict ratio order. -/
theorem strict_prefix (size : 2*m ≤ Fintype.card α) (group : G.card = 2*d+1)
    (gap : H < p) (low : P.Low m G d p) (ig : i ∈ G) (jg : j ∉ G) :
    P.l i * P.r j < P.l j * P.r i := by
  have hm := P.proper_quota (by omega) gap low
  obtain ⟨A, ca, ha, xi, xj⟩ := edge_base size group hm ig jg
  have ri : (insert i A).card = m := by rw [card_insert_of_not_mem xi, ca]
  have rj : (insert j A).card = m := by rw [card_insert_of_not_mem xj, ca]
  have small : P.U (insert i A) ≤ H := by
    apply le_of_not_gt
    intro h
    have q := (P.detects_low size group.le gap low ri).mp h
    rw [hits_insert_in ig xi, ha] at q
    omega
  have high := gap.trans_le (low _ rj (by rw [hits_insert_out jg, ha]))
  have ij : i ≠ j := fun e => jg (e ▸ ig)
  exact P.exchange ij xi xj (small.trans_lt high)

end Probes
end Quota
