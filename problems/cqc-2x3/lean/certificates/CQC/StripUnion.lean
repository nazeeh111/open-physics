import CQC.StripGroup
import CQC.Strip1281Row

/-! Combine both sets of kernel decisions. An address used by both
developments occurs exactly once in the selected set. Only the final
global implication below has a residual table hypothesis. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Combined
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000

theorem complete : AllSelected := assemble checked1281

theorem remaining : passed = true ↔ ∀ i ∈ unverified selected, row i = true :=
  residual_iff complete

theorem classified {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : region (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  region_bound complete hp hs h

end CQC.Cover.Boxes.Recorded.Concrete.Combined

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem combined_product
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (region : Concrete.Combined.region (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
      (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/6400000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Concrete.Combined.region_product Concrete.Combined.complete
    (paired_frames ha hb) ⟨hm,ht⟩ region)

theorem exact_after_selected
    (h : ∀ i ∈ Concrete.unverified Concrete.Combined.selected, Concrete.row i = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      Readout.factor * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Readout.exact_from_table (Concrete.Combined.remaining.mpr h)
    (paired_frames ha hb) ⟨hm,ht⟩)

end CQC.Cover.Support

namespace MeasurementStatement
open Matrix
open scoped Matrix ComplexOrder

/-- Information and entropies are explicit sums in bits over positive terms.
The two bases on each side may have arbitrary complex phases. -/
theorem combined (ρ : Joint) (h : ρ.PosSemidef) (ht : ρ.trace = 1)
    (Q₁ R₁ : unitaryGroup A ℂ) (Q₂ R₂ : unitaryGroup B ℂ)
    (ha : ∀ i j, Complex.normSq (((Q₁ : Matrix A A ℂ)ᴴ * (R₁ : Matrix A A ℂ)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq (((Q₂ : Matrix B B ℂ)ᴴ * (R₂ : Matrix B B ℂ)) i j) = 1/3)
    (hr : CQC.Cover.Boxes.Recorded.Concrete.Combined.region
      (min (bias (table ρ Q₁ Q₂)) (bias (table ρ R₁ R₂)))
      (max (bias (table ρ Q₁ Q₂)) (bias (table ρ R₁ R₂)))) :
    information (table ρ Q₁ Q₂) + information (table ρ R₁ R₂) +
      1/6400000000 * (information (table ρ Q₁ Q₂) * information (table ρ R₁ R₂)) ≤
      entropy (positiveA h) + entropy (positiveB h) - entropy h :=
  CQC.Cover.Support.combined_product (QA := Q₁) (RA := R₁) (QB := Q₂) (RB := R₂)
    ha hb h ht hr

end MeasurementStatement
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.complete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.remaining
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.classified
#print axioms CQC.Cover.Support.combined_product
#print axioms CQC.Cover.Support.exact_after_selected
#print axioms MeasurementStatement.combined
