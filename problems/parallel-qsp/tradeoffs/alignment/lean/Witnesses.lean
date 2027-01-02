import Transfer

/-! # Exact examples for the clipping transition and the parity cap -/

noncomputable section
open Finset
namespace Alignment
namespace Tests

theorem unit : E 1 100 = 0 := by
  rw [E_quarter (by decide) (by norm_num)]
  norm_num

theorem no_mass (k : ℕ) (hk : 0 < k) : E k 0 = 0 := by
  have h := integer_budget hk 0
  simpa using h

theorem lower_grid : E 5 (6/5) = 4/5 := by
  rw [E_between (j := 1) (by decide) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num)]
  norm_num [factor]

theorem transition : E 5 (4/3) = 4/5 ∧ gain 5 (4/3) 1 = gain 5 (4/3) 2 := by
  rw [E_between (j := 1) (by decide) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num)]
  norm_num [gain,factor]

theorem upper_grid : E 5 (3/2) = 9/10 := by
  rw [E_between (j := 1) (by decide) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num)]
  norm_num [factor]

theorem plateau : E 5 10 = 6/5 := by
  rw [E_quarter (by decide) (by norm_num)]
  norm_num

theorem width_six : E 6 3 = 3/2 := by
  rw [E_quarter (by decide) (by norm_num)]
  norm_num

theorem actual_pair :
    let p (i : ℕ) : ℝ := if i < 2 then 3/4 else 0
    let q (_ : ℕ) : ℝ := 3/10
    total 5 p = 3/2 ∧ total 5 q = 3/2 ∧ loss 5 p q = 9/10 := by
  norm_num [loss,total,overlap,sum_range_succ]

end Tests
end Alignment
