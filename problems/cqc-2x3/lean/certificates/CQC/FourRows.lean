import CQC.ThreeRows
import CQC.TwinB01_0073
import CQC.BoundedGap

/-! Link the bounded rectangle and the three earlier rectangles to the
very same physical inequality and reduce the outstanding finite test. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem of_both (i : Address)
    (h : Enclose.Words.test (Index.entry i) (Enclose.Words.Archive.input i) = true ∧
           (Sweep.Ordered.pair i).run (Index.entry i) = true) : row i = true := by
  rw [row, RowChecks.test, Bool.and_eq_true, MatrixExecution.correct]
  exact ⟨h.1, h.2⟩

theorem checked72 : row 72 = true :=
  of_both 72 TwinB01_0073.success

theorem outside_four :
    passed = true ↔
      ∀ i : Address, i ≠ 72 → i ≠ 1272 → i ≠ 1273 → i ≠ 1282 → row i = true := by
  rw [remaining]
  refine ⟨fun h i _ => h i, fun h i a b c => ?_⟩
  by_cases e : i = 72
  · subst i
    exact checked72
  exact h i e a b c

def four (x z : ℝ) : Prop := Region x z ∨ SampleB01_0073.region x z

theorem on_four {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : four (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  rcases h with old | fresh
  · exact classified hp hs old
  exact classified_at_row 72 checked72 hp hs (SampleB01_0073.coordinates fresh.1 fresh.2)

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.of_both
#print axioms CQC.Cover.Boxes.Recorded.Concrete.checked72
#print axioms CQC.Cover.Boxes.Recorded.Concrete.outside_four
#print axioms CQC.Cover.Boxes.Recorded.Concrete.on_four
