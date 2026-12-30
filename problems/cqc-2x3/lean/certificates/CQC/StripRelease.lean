import CQC.StripExact
import CQC.StripComplete

/-! The exact coefficient and the rounded consequence have the same
one finite hypothesis. The coefficient is fixed before the state
and bases are chosen. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.Entropy CQC.Cover.Physical CQC.Cover.Rigidity
open CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3000000

theorem exact_from_table (h : Concrete.passed = true)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    factor * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  have ok (u : strong Q R M) :
      factor * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
        defect Q R M :=
    (mul_le_mul_of_nonneg_right bracket.2
      (mul_nonneg (measured_bits Q hs).1 (measured_bits R hs).1)).trans u
  rcases product_cases hp hs with g|⟨i,k⟩|⟨ha,t⟩
  · exact ok g
  · exact ok (strong_row hp hs (Concrete.all_rows.mp h i) k)
  exact exact_plane hp.1 hs ha t

end CQC.Cover.Readout

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem exact_from_table (h : Concrete.passed = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      Readout.factor * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Readout.exact_from_table h (paired_frames ha hb) ⟨hm,ht⟩)

end CQC.Cover.Support
#print axioms CQC.Cover.Readout.exact_from_table
#print axioms CQC.Cover.Support.exact_from_table
