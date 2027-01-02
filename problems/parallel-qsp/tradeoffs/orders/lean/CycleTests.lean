import CycleSharp
import CycleResidues

/-!
# One six-label table, two incomparable divisors

The same real array attains the bounds for two groups and for three.
The last calculation checks that unequal primitive degrees combine
to balanced degrees at both widths.
-/

noncomputable section
open Finset
namespace Cycle
namespace Tests

def table : ℕ → Fin 6 → ℝ := model 6

theorem entry : table 0 (1 : Fin 6) = -2/3 := by
  norm_num [table, model, vertex]

theorem wrap : edgeMax 6 table 5 = 1 := by
  rw [table, model_edge (by decide : 5 ∈ range 6) (by decide)]
  norm_num

theorem fixed : edgeMax 6 table 0 = 0 := by
  rw [table, model_edge (by decide : 0 ∈ range 6) (by decide)]
  norm_num

theorem unit_cost : cost 6 table = 1 := model_cost (by decide)

theorem combined_zero : fullPeak 6 table = 0 := model_full

/-- The maximum possible sum for each grouping, attained by this array. -/
theorem exact_divisor {d : ℕ} (hd : 0 < d) (dvd : d ∣ 6) :
    ∑ r, peak table (fiber 6 (residue hd) r) = ((d:ℝ)-1)/2 := by
  have c := all_tight (by decide : 2 ≤ 6) (residue hd)
  rw [model_full, sub_zero, model_cost (by decide), one_mul,
      all_residue_prices (NeZero.pos 6) hd dvd] at c
  exact c

theorem pair_half :
    ∑ r, peak table (fiber 6 (residue (by decide : 0 < 2)) r) = 1/2 := by
  rw [exact_divisor (by decide : 0 < 2) (by decide)]
  norm_num

theorem triple_one :
    ∑ r, peak table (fiber 6 (residue (by decide : 0 < 3)) r) = 1 := by
  rw [exact_divisor (by decide : 0 < 3) (by decide)]
  norm_num

theorem quotas :
    (∑ i ∈ fiber 6 (residue (by decide : 0 < 2)) 0, quota 3 5 i) = 12 ∧
    (∑ i ∈ fiber 6 (residue (by decide : 0 < 2)) 1, quota 3 5 i) = 11 ∧
    (∑ i ∈ fiber 6 (residue (by decide : 0 < 3)) 0, quota 3 5 i) = 8 ∧
    (∑ i ∈ fiber 6 (residue (by decide : 0 < 3)) 1, quota 3 5 i) = 8 ∧
    (∑ i ∈ fiber 6 (residue (by decide : 0 < 3)) 2, quota 3 5 i) = 7 := by
  simp_rw [grouped_quota (by decide : 0 < 2) (by decide : 2 ∣ 6) 3 (by decide : 5 ≤ 6),
    grouped_quota (by decide : 0 < 3) (by decide : 3 ∣ 6) 3 (by decide : 5 ≤ 6)]
  decide

end Tests
end Cycle
