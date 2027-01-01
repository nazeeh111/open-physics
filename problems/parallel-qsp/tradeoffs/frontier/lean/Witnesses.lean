import Overlap

/-! # Small witnesses, edge widths and a nonunique maximum -/

noncomputable section
open Finset

namespace Frontier
namespace Tests

theorem width_one : cut 1 = 0 ∧ one 1 0 = 0 ∧ two 1 0 0 = 0 := by decide

theorem width_two : cut 2 = 1 ∧ one 2 0 = 1 ∧ one 2 1 = 2 ∧ two 2 1 1 = 2 := by
  decide

theorem width_three : cut 3 = 2 ∧ one 3 2 = 5 ∧ two 3 1 2 = 6 := by
  decide

theorem tied_four : one 4 2 = 9 ∧ one 4 3 = 9 ∧ two 4 2 3 = 11 := by
  decide

theorem tied_seven : cut 7 = 4 ∧ one 7 4 = 30 ∧ one 7 5 = 30 ∧ two 7 3 5 = 35 := by
  decide

theorem four : B 4 = 9/8 := by
  have h : cut 4 = 2 := by decide
  unfold B
  rw [h]
  norm_num

theorem four_pair : D 4 = 11/8 := by
  have h : (4*(3*4-1)/4 : ℕ) = 11 := by decide
  unfold D
  rw [h]
  norm_num

theorem four_weights : interpolate 4 (2/3) (1/3) = 13/12 := by
  rw [interpolate, four, four_pair]
  norm_num [interior]

theorem three : B 3 = 5/6 := by
  have h : cut 3 = 2 := by decide
  unfold B
  rw [h]
  norm_num

theorem ceiling_witness : cut 5 = 3 ∧ 2*(5-1)/3 = 2 ∧ one 5 2 < one 5 3 := by
  decide

end Tests
end Frontier
