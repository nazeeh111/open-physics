import CQC.FilledGeometry
import CQC.PendingSegment1292To1297

/-! Apply the five additional row decisions. The first theorem checks
all 26 rows. Only the global corollary needs the remaining rows. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Filled
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000

theorem complete : ∀ i ∈ selected, row i = true :=
  selected_ok Pending.block1292to1297

theorem remaining : passed = true ↔ ∀ i ∈ unverified selected, row i = true :=
  residual_iff complete

theorem classified {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : region (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  region_bound Pending.block1292to1297 hp hs h

open CQC.Cover.Boundary CQC.Cover.Rigidity CQC.Cover.Relative

/-- A relative lower bound with the larger constant of these rectangles.
Its coefficient vanishes when either readout is uniform. -/
def coefficient (Q R : Setting) (M : Mat AB) : ℝ :=
  1/400000000 * smallMean Q R M ^ 2 * (1 - largeMean Q R M ^ 2)

theorem relative {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (h : region (smallMean Q R M) (largeMean Q R M)) :
    coefficient Q R M / (1 + coefficient Q R M) * quantum M ≤ defect Q R M := by
  have h0 : 0 ≤ coefficient Q R M :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (large_bound Q R hs))
  obtain ⟨ha,hb⟩ := weight_pair Q R M
  unfold CQC.Cover.Relative.rate at ha hb
  have a : coefficient Q R M ≤ 1/400000000 *
      (mean (bornTable R M)^2 * (1 - mean (bornTable Q M)^2)) := by
    unfold coefficient
    linarith only [ha]
  have b : coefficient Q R M ≤ 1/400000000 *
      (mean (bornTable Q M)^2 * (1 - mean (bornTable R M)^2)) := by
    unfold coefficient
    linarith only [hb]
  have lower : coefficient Q R M *
      (mutualBits (bornTable Q M) + mutualBits (bornTable R M)) ≤ defect Q R M := by
    refine le_trans ?_ (weighted_gap hs (by norm_num) (classified hp hs h).1)
    rw [mul_add]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right a (measured_bits Q hs).1)
      (mul_le_mul_of_nonneg_right b (measured_bits R hs).1)) ?_
    unfold weightedBits
    exact le_of_eq (by ring)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [h0])]
  unfold defect at lower ⊢
  linarith only [lower]

end CQC.Cover.Boxes.Recorded.Concrete.Filled

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem filled_product
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (region : Concrete.Filled.region (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)
      (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/6400000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Concrete.Filled.region_product Concrete.Pending.block1292to1297
    (paired_frames ha hb) ⟨hm,ht⟩ region)

theorem after_filled
    (h : ∀ i ∈ Concrete.unverified Concrete.Filled.selected, Concrete.row i = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      Readout.factor * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Readout.exact_from_table (Concrete.Filled.remaining.mpr h)
    (paired_frames ha hb) ⟨hm,ht⟩)

end CQC.Cover.Support

namespace MeasurementStatement
open Matrix
open scoped Matrix ComplexOrder

/-- Information and entropies are explicit sums in bits over positive terms.
The two bases on each side may have arbitrary complex phases. -/
theorem filled (ρ : Joint) (h : ρ.PosSemidef) (ht : ρ.trace = 1)
    (Q₁ R₁ : unitaryGroup A ℂ) (Q₂ R₂ : unitaryGroup B ℂ)
    (ha : ∀ i j, Complex.normSq (((Q₁ : Matrix A A ℂ)ᴴ * (R₁ : Matrix A A ℂ)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq (((Q₂ : Matrix B B ℂ)ᴴ * (R₂ : Matrix B B ℂ)) i j) = 1/3)
    (hr : CQC.Cover.Boxes.Recorded.Concrete.Filled.region
      (min (bias (table ρ Q₁ Q₂)) (bias (table ρ R₁ R₂)))
      (max (bias (table ρ Q₁ Q₂)) (bias (table ρ R₁ R₂)))) :
    information (table ρ Q₁ Q₂) + information (table ρ R₁ R₂) +
      1/6400000000 * (information (table ρ Q₁ Q₂) * information (table ρ R₁ R₂)) ≤
      entropy (positiveA h) + entropy (positiveB h) - entropy h :=
  CQC.Cover.Support.filled_product (QA := Q₁) (RA := R₁) (QB := Q₂) (RB := R₂)
    ha hb h ht hr

end MeasurementStatement
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Filled.complete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Filled.remaining
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Filled.classified
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Filled.relative
#print axioms CQC.Cover.Support.filled_product
#print axioms CQC.Cover.Support.after_filled
#print axioms MeasurementStatement.filled
