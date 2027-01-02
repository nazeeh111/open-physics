import CycleGrouping
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Returning to product bounds

The analytical application supplies an upper bound on the combined
smoothed log and a majorant for each grouped norm at some test.
The bridge below uses only those two inequalities. In particular
it permits a zero value for a grouped norm.
-/

noncomputable section
open Finset
namespace Cycle

variable {X G : Type*} [Fintype G] [DecidableEq G] [Nonempty X]
variable {n : ℕ} {F : ℕ → X → ℝ} {M : ℕ → ℝ}

/-- The factor of one from the smoothed-log estimate may be any real error E. -/
theorem product_bound (hn : 0 < n) (h : Caps n F M) {R E : ℝ} (hr : 0 < R)
    (bound : ∀ x, ∑ i ∈ range n, F i x ≤ Real.log R + E)
    (g : ℕ → G) (y : G → ℝ) (nonneg : ∀ b, 0 ≤ y b)
    (major : ∀ b, ∃ x, y b ≤ Real.exp (groupLog F (fiber n g b) x)) :
    (∏ b, y b) / R ≤ Real.exp (E + (∑ t ∈ range n, M t) *
        ∑ b, price hn (fiber n g b)) := by
  choose x hx using major
  have hs := simultaneous hn h bound g x
  rw [div_le_iff₀ hr, mul_comm]
  calc
    _ ≤ ∏ b, Real.exp (groupLog F (fiber n g b) (x b)) :=
      prod_le_prod (fun b _ => nonneg b) (fun b _ => hx b)
    _ = Real.exp (∑ b, groupLog F (fiber n g b) (x b)) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply le_of_le_of_eq (Real.exp_le_exp.mpr hs)
      rw [add_assoc, Real.exp_add, Real.exp_log hr]

end Cycle
