import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Complementary bounds from a single quota

The finite type labels root occurrences. Each label carries the nonnegative
values of its factor at two probes. The mixed products are compared without
dividing by any probe value. In particular, a probe can hit an actual root.
-/

noncomputable section
open Finset
namespace Quota

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The full products at the two probes are bounded by H. -/
structure Probes (α : Type*) [Fintype α] (H : ℝ) where
  l : α → ℝ
  r : α → ℝ
  left : ∀ i, 0 ≤ l i
  right : ∀ i, 0 ≤ r i
  all_left : (∏ i, l i) ≤ H
  all_right : (∏ i, r i) ≤ H

/-- Count members of G inside the candidate row S. -/
def hits (G S : Finset α) : ℕ := (S ∩ G).card

omit [Fintype α] in
theorem hits_mono (G : Finset α) {S T : Finset α} (sub : S ⊆ T) :
    hits G S ≤ hits G T :=
  card_le_card (inter_subset_inter_right sub)

theorem hits_parts (G S : Finset α) : hits G S + hits Gᶜ S = S.card := by
  simpa only [hits, sdiff_eq_inter_compl] using card_inter_add_card_sdiff S G

theorem hits_compl (G S : Finset α) : hits G S + hits G Sᶜ = G.card := by
  simpa only [hits, inter_comm] using hits_parts S G

omit [Fintype α] [DecidableEq α] in
theorem choose_count {T : Finset α} {m : ℕ} (h : m ≤ T.card) :
    ∃ S ⊆ T, S.card = m := by
  obtain ⟨S, _, sub, q⟩ := exists_subsuperset_card_eq (empty_subset T) (by simp) h
  exact ⟨S, sub, q⟩

/-- Feasibility of a specified number of labels from G. -/
theorem row_with_hits {G : Finset α} {m a : ℕ}
    (ha : a ≤ m) (hin : a ≤ G.card) (hout : m-a ≤ Gᶜ.card) :
    ∃ S : Finset α, S.card = m ∧ hits G S = a := by
  obtain ⟨E, es, ec⟩ := choose_count hin
  obtain ⟨F, fs, fc⟩ := choose_count hout
  have dis : Disjoint E F := disjoint_left.mpr fun _ he hf => (mem_compl.mp (fs hf)) (es he)
  have cut : (E ∪ F) ∩ G = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨h, g⟩ := mem_inter.mp hx
      rcases mem_union.mp h with e|f
      · exact e
      · exact False.elim ((mem_compl.mp (fs f)) g)
    · intro e
      exact mem_inter.mpr ⟨mem_union.mpr (Or.inl e), es e⟩
  refine ⟨E ∪ F, ?_, ?_⟩
  · rw [card_union_of_disjoint dis, ec, fc]
    omega
  · rw [hits, cut, ec]

namespace Probes
variable {H p : ℝ} (P : Probes α H) {m d : ℕ} {S G : Finset α}

def U (S : Finset α) : ℝ := (∏ i ∈ S, P.l i) * ∏ i ∈ Sᶜ, P.r i

def V (S : Finset α) : ℝ := (∏ i ∈ S, P.r i) * ∏ i ∈ Sᶜ, P.l i

theorem reverse (S : Finset α) : P.U Sᶜ = P.V S := by
  rw [U, V, compl_compl, mul_comm]

omit [DecidableEq α] in
theorem left_nonneg (S : Finset α) : 0 ≤ ∏ i ∈ S, P.l i :=
  prod_nonneg fun i _ => P.left i

omit [DecidableEq α] in
theorem right_nonneg (S : Finset α) : 0 ≤ ∏ i ∈ S, P.r i :=
  prod_nonneg fun i _ => P.right i

omit [DecidableEq α] in
include P in
theorem H_nonneg : 0 ≤ H :=
  (P.right_nonneg univ).trans P.all_right

theorem probe_product (S : Finset α) :
    P.U S * P.V S = (∏ i, P.l i) * ∏ i, P.r i := by
  unfold U V
  rw [← prod_mul_prod_compl S P.l, ← prod_compl_mul_prod S P.r]
  ac_rfl

theorem exclusive (S : Finset α) (hu : H < P.U S) : P.V S ≤ H := by
  by_contra! hv
  have h : H*H < P.U S * P.V S :=
    mul_lt_mul_of_nonneg_of_pos hu hv.le P.H_nonneg (P.H_nonneg.trans_lt hv)
  rw [P.probe_product] at h
  exact (not_lt_of_ge (mul_le_mul P.all_left P.all_right
    (P.right_nonneg univ) P.H_nonneg)) h

/-- Inserting labels on which l is at least r never lowers the mixed product. -/
theorem grow {A T : Finset α} (h : A ⊆ T)
    (add : ∀ i ∈ T \ A, P.r i ≤ P.l i) : P.U A ≤ P.U T := by
  have parts : Aᶜ \ Tᶜ = T \ A := by
    ext i
    simp only [mem_sdiff, mem_compl, not_not, and_comm]
  have hr : (∏ i ∈ T \ A, P.r i) * ∏ i ∈ Tᶜ, P.r i = ∏ i ∈ Aᶜ, P.r i := by
    rw [← parts]
    exact prod_sdiff (compl_subset_compl.mpr h)
  have inc : (∏ i ∈ T \ A, P.r i) ≤ ∏ i ∈ T \ A, P.l i :=
    prod_le_prod (fun i _ => P.right i) add
  unfold U
  rw [← hr, ← prod_sdiff (f := P.l) h, ← mul_assoc,
    mul_comm (∏ i ∈ A, P.l i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right inc (P.left_nonneg A))
    (P.right_nonneg _)

/-- The smaller row either loses to the all-right probe or is dominated
by the original row. This works for every size m at most the size of T. -/
theorem compress_sharp {T : Finset α} (size : m ≤ T.card) :
    ∃ A ⊆ T, A.card = m ∧
      (P.U A ≤ P.U T ∨
        (P.U A ≤ (∏ i, P.r i) ∧ (0 < m → P.U A < ∏ i, P.r i))) := by
  let bad := T.filter fun i => P.l i < P.r i
  by_cases h : m ≤ bad.card
  · obtain ⟨A, sub, ca⟩ := choose_count h
    refine ⟨A, sub.trans (filter_subset _ T), ca, ?_⟩
    by_cases easy : P.U A ≤ P.U T
    · exact Or.inl easy
    have pos : 0 < P.U A :=
      (mul_nonneg (P.left_nonneg T) (P.right_nonneg Tᶜ)).trans_lt (lt_of_not_ge easy)
    have lr (i) (t : i ∈ A) : P.l i < P.r i := (mem_filter.mp (sub t)).2
    have nn : 0 < ∏ i ∈ Aᶜ, P.r i := by
      refine lt_of_le_of_ne (P.right_nonneg _) ?_
      intro he
      rw [U, ← he, mul_zero] at pos
      exact lt_irrefl _ pos
    have nz (i) (hi : i ∈ A) : 0 < P.l i := by
      refine lt_of_le_of_ne (P.left i) ?_
      intro he
      rw [U, prod_eq_zero hi he.symm, zero_mul] at pos
      exact lt_irrefl _ pos
    right
    unfold U
    rw [← prod_mul_prod_compl A P.r]
    constructor
    · exact mul_le_mul_of_nonneg_right
        (prod_le_prod (fun i _ => P.left i) (fun i t => (lr i t).le)) nn.le
    · intro hm
      exact mul_lt_mul_of_pos_right
        (prod_lt_prod_of_nonempty nz lr (card_pos.mp (hm.trans_eq ca.symm))) nn
  · obtain ⟨A, sup, sub, ca⟩ :=
      exists_subsuperset_card_eq (show bad ⊆ T from filter_subset _ T)
        (le_of_not_ge h) size
    refine ⟨A, sub, ca, Or.inl (P.grow sub ?_)⟩
    intro i hi
    obtain ⟨t, a⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun small => a (sup (mem_filter.mpr ⟨t,small⟩))

theorem compress {T : Finset α} (size : m ≤ T.card) :
    ∃ A ⊆ T, A.card = m ∧
      (P.U A ≤ (∏ i, P.r i) ∨ P.U A ≤ P.U T) := by
  obtain ⟨A, sub, ca, h⟩ := P.compress_sharp size
  exact ⟨A, sub, ca, h.elim Or.inr (fun a => Or.inl a.1)⟩

/-- With positive row size, equality at the all-right probe is allowed.
Only that one full product needs to be bounded by the proposed price. -/
theorem transfer_at_boundary (size : 2*m ≤ Fintype.card α) (hm : 0 < m)
    (group : G.card ≤ 2*d+1) (price : (∏ i, P.r i) ≤ p)
    (low : ∀ A : Finset α, A.card = m → hits G A ≤ d → p ≤ P.U A)
    (row : S.card = m) (high : d < hits G S) : p ≤ P.V S := by
  have hc : hits G Sᶜ ≤ d := by have := hits_compl G S; omega
  have h : m ≤ Sᶜ.card := by rw [card_compl]; omega
  obtain ⟨A, sub, ca, le⟩ := P.compress_sharp h
  have good := low A ca ((hits_mono G sub).trans hc)
  rw [← P.reverse]
  exact good.trans (le.resolve_right fun bad => not_le_of_gt (bad.2 hm) (price.trans good))

/-- If the complement of S meets the quota then it contains a smaller
witness. A strict gain over H forces the second alternative. -/
theorem witness (size : 2*m ≤ Fintype.card α)
    (row : S.card = m) (q : hits G Sᶜ ≤ d) :
    ∃ A : Finset α, A.card = m ∧ hits G A ≤ d ∧
      (P.U A ≤ H ∨ P.U A ≤ P.V S) := by
  have h : m ≤ Sᶜ.card := by rw [card_compl]; omega
  obtain ⟨A, sub, ca, le⟩ := P.compress h
  refine ⟨A,ca,(hits_mono G sub).trans q,?_⟩
  rw [← P.reverse]
  exact le.imp_left fun t => t.trans P.all_right

/-- Transfer of an arbitrary lower bound strictly higher than the full norm.
The group can have size at most 2d+1 and the inventory can be larger than 2m. -/
theorem transfer (size : 2*m ≤ Fintype.card α) (group : G.card ≤ 2*d+1)
    (gap : H < p) (low : ∀ A : Finset α, A.card = m → hits G A ≤ d → p ≤ P.U A)
    (row : S.card = m) (high : d < hits G S) : p ≤ P.V S := by
  have hc : hits G Sᶜ ≤ d := by have := hits_compl G S; omega
  obtain ⟨A, ca, ha, h⟩ := P.witness size row hc
  have good := low A ca ha
  rcases h with h|h
  · exact False.elim (not_le_of_gt gap (good.trans h))
  · exact good.trans h

theorem threshold_transfer (size : 2*m ≤ Fintype.card α) (group : G.card ≤ 2*d+1)
    (low : ∀ A : Finset α, A.card = m → hits G A ≤ d → H < P.U A)
    (row : S.card = m) (high : d < hits G S) : H < P.V S := by
  have hc : hits G Sᶜ ≤ d := by have := hits_compl G S; omega
  obtain ⟨A, ca, ha, h⟩ := P.witness size row hc
  exact (low A ca ha).trans_le (h.resolve_left (not_le_of_gt (low A ca ha)))

end Probes
end Quota
