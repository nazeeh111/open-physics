import QuotaNormal

/-!
# The quantitative reverse price when n = 2m + 1

The complement of a high row has m + 1 labels. Deleting any one
of them gives an admissible low row. Multiplying all m + 1 prices
counts factors with multiplicity, even when some values vanish.
-/

noncomputable section
open Finset
namespace Quota

variable {α : Type*} [DecidableEq α] {m : ℕ} {T : Finset α}

/-- In the product over the single omissions, each label occurs m times. -/
theorem omission_product (size : T.card = m + 1) (f : α → ℝ) :
    (∏ i ∈ T, ∏ j ∈ T.erase i, f j) = (∏ j ∈ T, f j) ^ m := by
  calc
    _ = ∏ i ∈ T, ∏ j ∈ T, if i ≠ j then f j else 1 := by
      refine prod_congr rfl ?_
      intro i _
      rw [← prod_filter, filter_ne]
    _ = ∏ j ∈ T, ∏ i ∈ T, if i ≠ j then f j else 1 := prod_comm
    _ = ∏ j ∈ T, f j ^ m := by
      refine prod_congr rfl ?_
      intro j hj
      rw [← prod_filter, filter_ne', prod_const, card_erase_of_mem hj, size,
        Nat.add_sub_cancel]
    _ = _ := prod_pow T m f

namespace Probes

variable [Fintype α] {H p : ℝ} (P : Probes α H)
variable {d : ℕ} {G S : Finset α}

/-- Omitting i puts its right value into the price. Over all omissions
the extra right factors combine to give the entire right product. -/
theorem omission_identity (size : T.card = m + 1) :
    (∏ i ∈ T, P.U (T.erase i)) = P.U T ^ m * ∏ i, P.r i := by
  calc
    _ = (∏ i ∈ T, ∏ j ∈ T.erase i, P.l j) *
        ∏ i ∈ T, (P.r i * ∏ j ∈ Tᶜ, P.r j) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl ?_
      intro i hi
      have out : i ∉ Tᶜ := fun h => mem_compl.mp h hi
      rw [U, compl_erase, prod_insert out]
    _ = _ := by
      rw [omission_product size, prod_mul_distrib, prod_const, size,
        pow_succ, U, mul_pow, ← prod_mul_prod_compl T P.r]
      ac_rfl

/-- The exact right product can be used in the odd power inequality.
The low-class bound may be any nonnegative number. -/
theorem odd_power_right (size : Fintype.card α = 2*m + 1) (group : G.card ≤ 2*d + 1)
    (nonneg : 0 ≤ p) (low : P.Low m G d p) (row : S.card = m)
    (high : d < hits G S) :
    p ^ (m + 1) ≤ P.V S ^ m * ∏ i, P.r i := by
  have count : Sᶜ.card = m + 1 := by rw [card_compl, row, size]; omega
  have cap : hits G Sᶜ ≤ d := by have := hits_compl G S; omega
  calc
    p ^ (m + 1) = ∏ _i ∈ Sᶜ, p := by rw [prod_const, count]
    _ ≤ ∏ i ∈ Sᶜ, P.U (Sᶜ.erase i) := by
      refine prod_le_prod (fun _ _ => nonneg) ?_
      intro i hi
      exact low _ (by rw [card_erase_of_mem hi, count, Nat.add_sub_cancel])
        ((hits_mono G (erase_subset _ _)).trans cap)
    _ = _ := by rw [P.omission_identity count, P.reverse]

/-- At odd degree a strict low-class price yields the stronger power bound
for the reversed probes on every high row. -/
theorem odd_power (size : Fintype.card α = 2*m + 1) (group : G.card ≤ 2*d + 1)
    (gap : H < p) (low : P.Low m G d p) (row : S.card = m)
    (high : d < hits G S) :
    p ^ (m + 1) ≤ P.V S ^ m * H := by
  have rev : 0 ≤ P.V S := mul_nonneg (P.right_nonneg S) (P.left_nonneg Sᶜ)
  exact (P.odd_power_right size group (P.H_nonneg.trans gap.le) low row high).trans
    (mul_le_mul_of_nonneg_left P.all_right (pow_nonneg rev _))

/-- Strict improvement and positivity of the full right product are
consequences, with no positivity assumption on individual evaluations. -/
theorem odd_strict_transfer (size : Fintype.card α = 2*m + 1)
    (group : G.card ≤ 2*d + 1) (gap : H < p) (low : P.Low m G d p)
    (row : S.card = m) (high : d < hits G S) :
    p < P.V S ∧ 0 < ∏ i, P.r i := by
  have pos := P.H_nonneg.trans_lt gap
  constructor
  · by_contra! small
    have rev : 0 ≤ P.V S := mul_nonneg (P.right_nonneg S) (P.left_nonneg Sᶜ)
    have bound := (P.odd_power size group gap low row high).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rev small m) P.H_nonneg)
    rw [pow_succ] at bound
    exact not_le_of_gt (mul_lt_mul_of_pos_left gap (pow_pos pos m)) bound
  · by_contra! zero
    have bound := P.odd_power_right size group pos.le low row high
    rw [le_antisymm zero (P.right_nonneg univ), mul_zero] at bound
    exact not_le_of_gt (pow_pos pos _) bound

end Probes
end Quota
