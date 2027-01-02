import CQC.PairPivots
import CQC.BlockAssembly

/-! Keep the complete planarity and pivot coverage tests. Only the arithmetic
on the nine control matrices has changed. -/
noncomputable section
namespace CQC.Cover.Grid
open CQC.Cover.Elimination Finset

noncomputable def quickPass {ι : Type} [LinearOrder ι] [Fintype ι]
    (P : Table ι) (s : Schedule ι) : Bool :=
  decide (∀ i j, j ≤ i → (P i j).poly.planar = true) &&
    decide (∀ k l, indices (s k l) = univ ∧
      Natural.accelerated (controls P k l) (s k l) = true)

theorem quickPass_eq {ι : Type} [LinearOrder ι] [Fintype ι] (P : Table ι) (s : Schedule ι) :
    quickPass P s = passes P s := by
  apply Bool.eq_iff_iff.mpr
  simp only [quickPass,passes,Bool.and_eq_true,decide_eq_true_eq,Natural.accelerated_eq]

end CQC.Cover.Grid
#print axioms CQC.Cover.Grid.quickPass_eq
