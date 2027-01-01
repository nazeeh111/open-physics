import QuotaCore

/-!
# Normal form of strict balanced certificates

For two possibly unrelated pairs of probes, a common strict lower bound
forces an odd group after a possible interchange of the classes. The same
bound survives when the probes of the other class are replaced by the
reverse of the first pair. The proof does not require any probe quotient.
-/

noncomputable section
open Finset
namespace Quota
namespace Probes

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {H p : ℝ} (P Q : Probes α H)
variable {m d : ℕ} {G : Finset α}

/-- Reverse the roles of the two test points. -/
def swap : Probes α H where
  l := P.r
  r := P.l
  left := P.right
  right := P.left
  all_left := P.all_right
  all_right := P.all_left

/-- A lower bound on rows with at most d labels in G. -/
def Low (m : ℕ) (G : Finset α) (d : ℕ) (p : ℝ) : Prop :=
  ∀ A : Finset α, A.card = m → hits G A ≤ d → p ≤ P.U A

/-- A lower bound on the complementary class of rows. -/
def High (m : ℕ) (G : Finset α) (d : ℕ) (p : ℝ) : Prop :=
  ∀ A : Finset α, A.card = m → d < hits G A → p ≤ P.U A

/-- P and Q may be independent pairs of probes. -/
def Both (m : ℕ) (G : Finset α) (d : ℕ) (p : ℝ) : Prop :=
  P.Low m G d p ∧ Q.High m G d p

theorem high_complement (hm : d < m) :
    P.High m G d p ↔ P.Low m Gᶜ (m-d-1) p := by
  constructor
  · intro h S row quota
    exact h S row (by have := hits_parts G S; omega)
  · intro h S row quota
    exact h S row (by have := hits_parts G S; omega)

theorem shared_pair (size : 2*m ≤ Fintype.card α) (group : G.card ≤ 2*d+1)
    (gap : H < p) (low : P.Low m G d p) :
    P.Both P.swap m G d p :=
  ⟨low, fun _ row high => P.transfer size group gap low row high⟩

/-- A single choice of probes never certifies a strict gain on every row. -/
theorem small_row (size : m ≤ Fintype.card α) :
    ∃ A : Finset α, A.card = m ∧ P.U A ≤ H := by
  obtain ⟨A, _, ca, h⟩ := P.compress (T := univ) (by simpa using size)
  refine ⟨A,ca,h.elim (fun h => h.trans P.all_right) ?_⟩
  intro le
  have eq : P.U univ = ∏ i, P.l i := by simp [U]
  exact (le.trans_eq eq).trans P.all_left

theorem proper_quota (size : m ≤ Fintype.card α) (gap : H < p)
    (low : P.Low m G d p) : d < m := by
  obtain ⟨A, ca, h⟩ := P.small_row size
  by_contra! bad
  have le : hits G A ≤ d := (card_le_card inter_subset_left).trans (ca.le.trans bad)
  exact (not_le_of_gt gap) ((low A ca le).trans h)

/-- A too-small group puts one row and all m-subsets of its complement
in the low class. Compression and the product identity rule this out. -/
theorem lower_size (size : 2*m ≤ Fintype.card α) (gap : H < p)
    (low : P.Low m G d p) : 2*d+1 ≤ G.card := by
  have hm := P.proper_quota (by omega) gap low
  by_contra! bad
  let a := min d G.card
  have ha : a ≤ m := (min_le_left _ _).trans hm.le
  have out : m-a ≤ Gᶜ.card := by
    rw [card_compl]
    unfold a
    omega
  obtain ⟨S, row, hS⟩ := row_with_hits ha (min_le_right _ _) out
  have hu : H < P.U S := gap.trans_le (low S row (hS.le.trans (min_le_left _ _)))
  have hc : hits G Sᶜ ≤ d := by
    have := hits_compl G S
    unfold a at hS
    omega
  obtain ⟨A, ca, q, h⟩ := P.witness size row hc
  have la := gap.trans_le (low A ca q)
  exact not_le_of_gt la (h.elim id (fun le => le.trans (P.exclusive S hu)))

/-- This interval for the possible cardinality is valid also when N>2m+1. -/
theorem sizes (size : 2*m ≤ Fintype.card α) (gap : H < p)
    (cert : P.Both Q m G d p) :
    d < m ∧ 2*d+1 ≤ G.card ∧ G.card ≤ Fintype.card α - 2*m + 2*d + 1 := by
  have hm := P.proper_quota (by omega) gap cert.1
  have hg := P.lower_size size gap cert.1
  have ho := Q.lower_size size gap ((Q.high_complement hm).mp cert.2)
  rw [card_compl] at ho
  exact ⟨hm, hg, by omega⟩

/-- Balanced lists have one of two normal forms. In the second, the classes
are interchanged by complementing the group, with both quotas adjusted. -/
theorem normal_form (size : 2*m ≤ Fintype.card α)
    (balanced : Fintype.card α ≤ 2*m+1) (gap : H < p)
    (cert : P.Both Q m G d p) :
    d < m ∧ ((G.card = 2*d+1 ∧ P.Both P.swap m G d p) ∨
      (Gᶜ.card = 2*(m-d-1)+1 ∧ Q.Both Q.swap m Gᶜ (m-d-1) p)) := by
  obtain ⟨hm,lo,hi⟩ := P.sizes Q size gap cert
  refine ⟨hm, ?_⟩
  by_cases h : G.card = 2*d+1
  · exact Or.inl ⟨h, P.shared_pair size h.le gap cert.1⟩
  · have gc : Gᶜ.card = 2*(m-d-1)+1 := by rw [card_compl]; omega
    exact Or.inr ⟨gc, Q.shared_pair size gc.le gap ((Q.high_complement hm).mp cert.2)⟩

/-- In the oriented form the strict rows of the first pair are exactly
the low class. Ties at H are allowed only in the other class. -/
theorem detects_low (size : 2*m ≤ Fintype.card α) (group : G.card ≤ 2*d+1)
    (gap : H < p) (low : P.Low m G d p)
    {A : Finset α} (row : A.card = m) :
    H < P.U A ↔ hits G A ≤ d := by
  constructor
  · intro hu
    by_contra! h
    exact (not_le_of_gt (gap.trans_le (P.transfer size group gap low row h)))
      (P.exclusive A hu)
  · exact fun q => gap.trans_le (low A row q)

/-- A sharp low-class witness also prices the global minimum when each
row cost is the maximum of its two probes and the full-product baseline. -/
def endpoint (A : Finset α) : ℝ := max H (max (P.U A) (P.V A))

theorem exact_minimum (size : 2*m ≤ Fintype.card α) (group : G.card ≤ 2*d+1)
    (gap : H < p) (low : P.Low m G d p)
    {A : Finset α} (row : A.card = m) (price : P.U A = p) :
    P.endpoint A = p ∧ IsLeast (P.endpoint '' {B : Finset α | B.card = m}) p := by
  have hv := P.exclusive A (gap.trans_eq price.symm)
  have e : P.endpoint A = p := by
    rw [endpoint, price, max_eq_left (hv.trans gap.le), max_eq_right gap.le]
  refine ⟨e, ⟨A,row,e⟩, ?_⟩
  rintro _ ⟨B, cb, rfl⟩
  change B.card = m at cb
  apply le_trans _ (le_max_right H _)
  rcases le_or_gt (hits G B) d with q|q
  · exact (low B cb q).trans (le_max_left _ _)
  · exact (P.transfer size group gap low cb q).trans (le_max_right _ _)

end Probes
end Quota
