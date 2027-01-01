import QuotaPrefix
import QuotaOdd
import Mathlib.Tactic.NormNum

/-!
# Exact tests of the balanced certificate

The marked label vanishes at one probe. Every ordinary left entry is two.
The all-right product equals one. In the odd example the reverse bound
is eight, strictly larger than the low minimum of four.
-/

noncomputable section
open Finset
namespace Quota
namespace Tests

variable {α : Type*} [Fintype α] [DecidableEq α]

def marked (z : α) : Probes α 1 where
  l := fun i => if i = z then 0 else 2
  r := fun _ => 1
  left i := by split <;> norm_num
  right _ := by norm_num
  all_left := by
    rw [prod_eq_zero (f := fun i => if i = z then (0:ℝ) else 2) (mem_univ z) (if_pos rfl)]
    norm_num
  all_right := by simp

theorem ordinary (z : α) (A : Finset α) (miss : z ∉ A) :
    (marked z).U A = 2^A.card := by
  have e : (∏ i ∈ A, (marked z).l i) = ∏ _i ∈ A, (2:ℝ) := by
    refine prod_congr rfl ?_
    intro i hi
    exact if_neg (fun h : i = z => miss (h ▸ hi))
  rw [Probes.U, e]
  simp [marked]

theorem low_four (z : α) : (marked z).Low 2 {z} 0 4 := by
  intro A ha q
  have miss : z ∉ A := by
    intro hz
    have ht : 0 < hits {z} A := card_pos.mpr
      ⟨z, mem_inter.mpr ⟨hz, mem_singleton_self _⟩⟩
    omega
  rw [ordinary z A miss, ha]
  norm_num

theorem even_transfer : (marked (0 : Fin 4)).swap.High 2 {0} 0 4 := by
  exact ((marked (0 : Fin 4)).shared_pair (by simp) (by simp)
    (by norm_num) (low_four _)).2

theorem odd_transfer : (marked (0 : Fin 5)).Both (marked 0).swap 2 {0} 0 4 :=
  (marked (0 : Fin 5)).shared_pair (by simp) (by simp) (by norm_num) (low_four _)

theorem reversed_eight : (marked (0 : Fin 5)).V {0,1} = 8 := by
  rw [← Probes.reverse, ordinary _ _ (by simp), card_compl]
  norm_num

/-- On five labels the quantitative reverse price holds for every high row. -/
theorem odd_power_all {S : Finset (Fin 5)} (row : S.card = 2) (high : 0 < hits {0} S) :
    (4 : ℝ)^3 ≤ (marked (0 : Fin 5)).V S ^ 2 * 1 :=
  (marked (0 : Fin 5)).odd_power (m := 2) (d := 0) (G := {0})
    (by simp) (by simp) (by norm_num) (low_four _) row high

/-- Equality in the power bound is attained even though the forward
value on this high row vanishes. The reverse price is strictly larger. -/
theorem odd_power_tight :
    (4 : ℝ)^3 = (marked (0 : Fin 5)).V {0,1} ^ 2 * 1 ∧
    (4 : ℝ) < (marked (0 : Fin 5)).V {0,1} ∧
    (marked (0 : Fin 5)).U {0,1} = 0 := by
  have row : ({0,1} : Finset (Fin 5)).card = 2 := by decide
  have high : 0 < hits ({0} : Finset (Fin 5)) {0,1} := by decide
  have better := (marked (0 : Fin 5)).odd_strict_transfer (m := 2) (d := 0) (G := {0})
    (by simp) (by simp) (by norm_num) (low_four _) row high
  refine ⟨le_antisymm (odd_power_all row high) ?_, better.1, ?_⟩
  · rw [reversed_eight]
    norm_num
  · simp [Probes.U, marked]

/-- With a zero full right product the nonnegative form still applies.
No cancellation of the missing factor is valid in this example. -/
theorem odd_zero_right :
    (0 : ℝ)^3 ≤ (marked (0 : Fin 5)).swap.V {0,1} ^ 2 *
        (∏ i, (marked (0 : Fin 5)).swap.r i) ∧
    (∏ i, (marked (0 : Fin 5)).swap.r i) = 0 := by
  let P := (marked (0 : Fin 5)).swap
  have low : P.Low 2 {0} 0 0 :=
    fun S _ _ => mul_nonneg (P.left_nonneg S) (P.right_nonneg Sᶜ)
  refine ⟨P.odd_power_right (m := 2) (d := 0) (G := {0}) (S := {0,1})
    (by simp) (by simp) le_rfl low (by decide) (by decide), ?_⟩
  exact prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [Probes.swap, marked])

theorem odd_exact : IsLeast
    ((marked (0 : Fin 5)).endpoint '' {A : Finset (Fin 5) | A.card = 2}) 4 := by
  have price : (marked (0 : Fin 5)).U {1,2} = 4 := by
    rw [ordinary _ _ (by decide), show ({1,2} : Finset (Fin 5)).card = 2 by decide]
    norm_num
  exact ((marked (0 : Fin 5)).exact_minimum (by simp) (by simp)
    (by norm_num) (low_four _) (by decide) price).2

/-- A counterexample below the all-right threshold. The forward product
is one quarter on every two-subset. The reverse value is one eighth. -/
def small : Probes (Fin 5) 1 where
  l := fun _ => 1/2
  r := fun _ => 1
  left _ := by norm_num
  right _ := by norm_num
  all_left := by norm_num [prod_const]
  all_right := by simp

theorem below_threshold :
    small.Low 2 {0} 0 (1/4) ∧ small.V {0,1} = 1/8 ∧ hits {0} ({0,1} : Finset (Fin 5)) > 0 := by
  refine ⟨?_, ?_, by decide⟩
  · intro A ha _
    norm_num [Probes.U, small, ha]
  · norm_num [Probes.V, small, card_compl]

/-- Three equal low entries and four equal high entries in sorted order. -/
def seven : Probes (Fin 7) 1 where
  l i := if i.val < 3 then 1/3 else 2
  r _ := 1
  left i := by split <;> norm_num
  right _ := by norm_num
  all_left := by
    let f : Fin 7 → ℝ := fun i => if i.val < 3 then 1/3 else 2
    have cut : (first 7 3).card = 3 := card_first (by decide)
    have low : (∏ i ∈ first 7 3, f i) = (1/3 : ℝ)^3 :=
      (prod_eq_pow_card (fun i hi => show f i = 1/3 from if_pos (mem_first.mp hi))).trans
        (by rw [cut])
    have high : (∏ i ∈ (first 7 3)ᶜ, f i) = (2 : ℝ)^4 := by
      have eq (i) (hi : i ∈ (first 7 3)ᶜ) : f i = 2 :=
        if_neg (fun h => mem_compl.mp hi (mem_first.mpr h))
      rw [prod_eq_pow_card eq, card_compl, cut, Fintype.card_fin]
    change (∏ i, f i) ≤ 1
    rw [← prod_mul_prod_compl (first 7 3) f,low,high]
    norm_num
  all_right := by simp

theorem seven_order (i j : Fin 7) (ij : i.val ≤ j.val) :
    seven.l i * seven.r j ≤ seven.l j * seven.r i := by
  simp only [seven,mul_one]
  split_ifs <;> first | omega | norm_num

theorem seven_row : prefixRow 7 3 1 = {0,3,4} := by decide

theorem seven_price : seven.U (prefixRow 7 3 1) = 4/3 := by
  have a : (0 : Fin 7) ∉ ({3,4} : Finset (Fin 7)) := by decide
  have b : (3 : Fin 7) ∉ ({4} : Finset (Fin 7)) := by decide
  rw [seven_row,Probes.U,prod_insert a,prod_insert b,prod_singleton]
  have three : ¬ (3 : Fin 7).val < 3 := by decide
  have four : ¬ (4 : Fin 7).val < 3 := by decide
  norm_num [seven,three,four]

/-- Even when the second probes may vary, a three-member group at cap
one certifies a strict threshold exactly up to the value four thirds. -/
theorem seven_threshold {p : ℝ} (gap : 1 < p) :
    (∃ (K : Finset (Fin 7)) (Q : Probes (Fin 7) 1),
      K.card = 3 ∧ seven.Both Q 3 K 1 p) ↔ p ≤ 4/3 := by
  rw [← seven_price]
  exact seven.prefix_certificate (m := 3) (d := 1) (by decide) (by decide) seven_order gap

end Tests
end Quota
