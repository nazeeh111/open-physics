import CQC.SmallReduced
import CQC.ThreeEstimates

/-! This supplies the first application field from the ten
qutrit-only trace inequalities. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem square_input (h : SmallChecks) :
    ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1/5 → Regional (1/4000) x z := by
  intro x z _ _ hz Q R M hp hi _ he
  have ha := max_le_iff.mp (he.trans_le hz : largeMean Q R M ≤ 1/5)
  exact square_from_checks h hp hi ha.1 ha.2

end CQC.Cover.Application
